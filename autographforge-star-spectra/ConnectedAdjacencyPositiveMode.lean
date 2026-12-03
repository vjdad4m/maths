import ColorModeAdjacencyRadius

open Finset Matrix Polynomial SimpleGraph
namespace LapComplement
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem abs_top_mode (A : Matrix V V ℝ) (sym : A.IsHermitian) (nn : ∀ i j,0≤A i j)
    (r : ℝ) (ub : ∀ a : ℝ,A.charpoly.IsRoot a → a≤r) (x : V→ℝ)
    (hr : 0≤r) (act : A.mulVec x=r • x) :
    A.mulVec (fun i=>|x i|)=r • (fun i=>|x i|) := by
  let w : V→ℝ := fun i=>|x i|
  have s := abs_bilinear_le_abs_mode A nn x
  rw [act,dotProduct_smul] at s
  change |r*(x ⬝ᵥ x)|≤w ⬝ᵥ (A.mulVec w) at s
  have n : 0≤x ⬝ᵥ x := Finset.sum_nonneg fun i _=>mul_self_nonneg (x i)
  rw [abs_of_nonneg (mul_nonneg hr n),←abs_mode_norm x] at s
  exact rayleigh_attains_upper A r sym ub w ((rayleigh_bound A r sym ub w).antisymm s)

theorem nonnegative_connected_mode_positive (con : G.Connected) {w : V→ℝ}
    (wn : w≠0) (nn : ∀ i,0≤w i) {r : ℝ} (act : (G.adjMatrix ℝ).mulVec w=r • w) :
    ∀ i,0<w i := by
  have zero_next (i j : V) (e : G.Adj i j) (hi : w i=0) : w j=0 := by
    have q := congrFun act i
    change (G.adjMatrix ℝ).mulVec w i=r*w i at q
    rw [adjMatrix_mulVec_apply,hi,mul_zero] at q
    exact (sum_eq_zero_iff_of_nonneg (fun a _=>nn a)).mp q j ((G.mem_neighborFinset i j).mpr e)
  have ex : ∃ v,w v≠0 := by
    by_contra! h
    exact wn (funext h)
  obtain ⟨v,hv⟩ := ex
  intro u
  apply lt_of_le_of_ne (nn u)
  intro z
  have reach := (G.reachable_iff_reflTransGen v u).mp (con v u)
  induction reach with
  | refl => exact hv z.symm
  | tail _ e ih => exact ih ((zero_next _ _ e.symm z.symm).symm)

theorem connected_positive_mode_at_radius (con : G.Connected) (r : ℝ)
    (peak : IsGreatest {a : ℝ | (G.adjMatrix ℝ).charpoly.IsRoot a} r) :
    ∃ x : V→ℝ, (∀ i,0<x i) ∧ (G.adjMatrix ℝ).mulVec x=r • x := by
  obtain ⟨f,act,nf⟩ := (root_iff_nonzero_vector (G.adjMatrix ℝ) r).mp peak.1
  let w : V→ℝ := fun i=>|f i|
  have aw : (G.adjMatrix ℝ).mulVec w=r • w :=
    abs_top_mode (G.adjMatrix ℝ) (G.isHermitian_adjMatrix (R:=ℝ)) (adjacency_nonnegative G)
      r (fun a ha=>peak.2 ha) f (adjacency_peak_is_radius G r peak).1 act
  have nw : w≠0 := by
    intro h
    apply nf
    funext i
    exact abs_eq_zero.mp (congrFun h i)
  exact ⟨w,nonnegative_connected_mode_positive G con nw (fun i=>abs_nonneg _) aw,aw⟩

#print axioms connected_positive_mode_at_radius
end LapComplement
