import BipartiteTwoModeCompression

open Finset Matrix Polynomial SimpleGraph
namespace LapComplement
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem bipartite_modeDegree_ge_abs (c : G.Coloring (Fin 2)) (x : V→ℝ) (a : ℝ)
    (an : a≠0) (hn : x ⬝ᵥ x=1) (hx : (G.adjMatrix ℝ).mulVec x=a • x) :
    |a|≤modeDegree G x := by
  obtain ⟨y,_,_,_,xx,yy,_,_,_⟩ := bipartite_modes G c x a an hn hx
  have p := lap_num_nonneg G x
  have q := lap_num_nonneg G y
  rw [xx] at p
  rw [yy] at q
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- A nonzero degree imbalance makes the two-mode bound strictly stronger
than using the signed adjacency mode alone. -/
theorem bipartite_two_mode_strict (c : G.Coloring (Fin 2)) (x : V→ℝ) (a s : ℝ)
    (an : a≠0) (hn : x ⬝ᵥ x=1) (hx : (G.adjMatrix ℝ).mulVec x=a • x)
    (imb : modeDegreeImbalance G c x ≠ 0)
    (ub : ∀ t : ℝ,(G.lapMatrix ℝ).charpoly.IsRoot t → t≤s) :
    modeDegree G x+|a|<s := by
  have step : |a| < Real.sqrt (a^2+(modeDegreeImbalance G c x)^2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg a) (lt_add_of_pos_right _ (sq_pos_of_ne_zero imb))
  have q := bipartite_two_mode_compression G c x a s an hn hx ub
  linarith only [step,q]

#print axioms bipartite_two_mode_strict
end LapComplement
