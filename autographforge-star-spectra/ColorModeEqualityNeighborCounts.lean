import ColorModeEqualityVectors

open Finset Matrix Polynomial SimpleGraph
namespace LapComplement
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def colorNeighbors {k : ℕ} (c : V→Fin k) (u : V) (i : Fin k) : ℕ :=
  ((G.neighborFinset u).filter (fun w=>c w=i)).card

theorem colorVector_lap_at_other_class {k : ℕ} (c : G.Coloring (Fin k)) (x : V→ℝ)
    (u : V) (i : Fin k) (color : c u≠i) (const : ∀ w,x w=x u) :
    (G.lapMatrix ℝ).mulVec (colorVector c x i) u=
      -(k:ℝ)*(colorNeighbors G c u i:ℝ)*x u := by
  have one (w : V) : colorVector c x i w =
      (if c w=i then (k:ℝ)*x u else 0)-x u := by
    unfold colorVector colorMode
    rw [const w]
    by_cases h : c w=i
    · simp [h]
      ring
    · simp [h, Ne.symm h]
  rw [lapMatrix_mulVec_apply,one u,if_neg color]
  have sum : (∑ w ∈ G.neighborFinset u, colorVector c x i w) =
      (k:ℝ)*x u*(colorNeighbors G c u i:ℝ)-(G.degree u:ℝ)*x u := by
    simp only [one,Finset.sum_sub_distrib,Finset.sum_const,card_neighborFinset_eq_degree,nsmul_eq_mul]
    rw [show (∑ w∈G.neighborFinset u,if c w=i then (k:ℝ)*x u else 0) =
        ∑ w∈G.neighborFinset u,((k:ℝ)*x u)*(if c w=i then 1 else 0) by
      exact sum_congr rfl fun w _=>by by_cases h : c w=i <;> simp [h]]
    rw [←Finset.mul_sum,Finset.sum_boole]
    rfl
  rw [sum]
  ring

/-- At equality every vertex has the same number of neighbors in each
other color class; the count is exactly the upper spectral value divided by k. -/
theorem connected_coloring_bound_equality_counts (con : G.Connected) {k : ℕ}
    (c : G.Coloring (Fin k)) (kn : 1<k) (a s : ℝ)
    (rt : (G.adjMatrix ℝ).charpoly.IsRoot a)
    (ub : ∀ t : ℝ,(G.lapMatrix ℝ).charpoly.IsRoot t → t≤s)
    (eq : (k:ℝ)*a=((k:ℝ)-1)*s) (u : V) (i : Fin k) (ne : c u≠i) :
    (k:ℝ)*(colorNeighbors G c u i:ℝ)=s := by
  obtain ⟨x,act,nx⟩ := (root_iff_nonzero_vector (G.adjMatrix ℝ) a).mp rt
  have en := coloring_equality_lap_energy_zero G c kn x a s act ub eq
  have zero := ((G.posSemidef_lapMatrix ℝ).dotProduct_mulVec_zero_iff x).mp
    (by simpa only [star_trivial] using en)
  have cx := (G.lapMatrix_mulVec_eq_zero_iff_forall_reachable).mp zero
  have const : ∀ w,x w=x u := fun w=>cx w u (con w u)
  have xu : x u≠0 := by
    intro z
    apply nx
    funext w
    exact (const w).trans z
  have mode := coloring_equality_modes_top G c kn x a s act ub eq i
  have coord := congrFun mode u
  change (G.lapMatrix ℝ).mulVec (colorVector c x i) u=s*colorVector c x i u at coord
  rw [colorVector_lap_at_other_class G c x u i ne const] at coord
  have v0 : colorVector c x i u = -x u := by
    simp [colorVector,colorMode,Ne.symm ne]
  rw [v0] at coord
  apply mul_right_cancel₀ xu
  linear_combination -coord

#print axioms connected_coloring_bound_equality_counts
end LapComplement
