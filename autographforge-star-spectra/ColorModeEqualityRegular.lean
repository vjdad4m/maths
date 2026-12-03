import ColorModeConsequences

open Finset Matrix Polynomial SimpleGraph
namespace LapComplement
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem coloring_equality_lap_energy_zero {k : ℕ} (c : G.Coloring (Fin k)) (kn : 1<k)
    (x : V→ℝ) (a s : ℝ) (act : (G.adjMatrix ℝ).mulVec x=a • x)
    (ub : ∀ t : ℝ,(G.lapMatrix ℝ).charpoly.IsRoot t → t≤s)
    (eq : (k:ℝ)*a=((k:ℝ)-1)*s) :
    x ⬝ᵥ ((G.lapMatrix ℝ).mulVec x)=0 := by
  have h := colorMode_lap_aggregate G c x s ub
  have d := lap_num_nonneg G x
  rw [act,dotProduct_smul] at h
  rw [SimpleGraph.lapMatrix,sub_mulVec,dotProduct_sub,act,dotProduct_smul] at d ⊢
  simp only [smul_eq_mul] at h d ⊢
  apply le_antisymm _ d
  have kp : 0<(k:ℝ) := by exact_mod_cast (show 0<k by omega)
  have km : 0<(k:ℝ)-1 := sub_pos.mpr (by exact_mod_cast kn)
  apply le_of_mul_le_mul_left _ (mul_pos kp km)
  linear_combination h - (k:ℝ)*(x ⬝ᵥ x)*eq

theorem connected_lap_zero_adj_mode_regular (con : G.Connected) {x : V→ℝ} {a : ℝ}
    (nx : x≠0) (adj : (G.adjMatrix ℝ).mulVec x=a • x)
    (lap : x ⬝ᵥ ((G.lapMatrix ℝ).mulVec x)=0) :
    ∃ d : ℕ,G.IsRegularOfDegree d ∧ a=(d:ℝ) := by
  have la : (G.lapMatrix ℝ).mulVec x=0 := by
    exact (G.posSemidef_lapMatrix ℝ).dotProduct_mulVec_zero_iff x |>.mp (by simpa only [star_trivial] using lap)
  have const := (G.lapMatrix_mulVec_eq_zero_iff_forall_reachable).mp la
  have hD : (G.degMatrix ℝ).mulVec x=a • x := by
    rw [SimpleGraph.lapMatrix,sub_mulVec,adj] at la
    exact sub_eq_zero.mp la
  have ex : ∃ v,x v≠0 := by
    by_contra! h
    exact nx (funext h)
  obtain ⟨v,hv⟩ := ex
  have h (u : V) : (G.degree u:ℝ)=a := by
    have hu := const u v (con u v)
    have h' := congrFun hD u
    rw [degMatrix_mulVec_apply] at h'
    change (G.degree u:ℝ)*x u=a*x u at h'
    exact mul_right_cancel₀ (hu ▸ hv) h'
  exact ⟨G.degree v,fun i=>by exact_mod_cast (h i).trans (h v).symm,(h v).symm⟩

theorem connected_coloring_bound_equality_regular (con : G.Connected) {k : ℕ}
    (c : G.Coloring (Fin k)) (kn : 1<k) (a s : ℝ)
    (rt : (G.adjMatrix ℝ).charpoly.IsRoot a)
    (ub : ∀ t : ℝ,(G.lapMatrix ℝ).charpoly.IsRoot t → t≤s)
    (eq : (k:ℝ)*a=((k:ℝ)-1)*s) : ∃ d : ℕ,G.IsRegularOfDegree d ∧ a=(d:ℝ) := by
  obtain ⟨x,act,nx⟩ := (root_iff_nonzero_vector (G.adjMatrix ℝ) a).mp rt
  exact connected_lap_zero_adj_mode_regular G con nx act
    (coloring_equality_lap_energy_zero G c kn x a s act ub eq)

#print axioms connected_coloring_bound_equality_regular
end LapComplement
