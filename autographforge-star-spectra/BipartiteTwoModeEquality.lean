import BipartiteTwoModeEqualityForward
import BipartiteTwoModeInvariantAction
import BipartiteTwoModePositiveFlip

open Finset Matrix Polynomial SimpleGraph
namespace LapComplement
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem bipartite_two_mode_semiregular_greatest (c : G.Coloring (Fin 2)) (x : V→ℝ) (a : ℝ)
    (ap : 0<a) (xp : ∀ i,0<x i) (hn : x ⬝ᵥ x=1)
    (hx : (G.adjMatrix ℝ).mulVec x=a • x)
    (reg : ∀ i j,c i=c j → G.degree i=G.degree j) :
    IsGreatest {t : ℝ | (G.lapMatrix ℝ).charpoly.IsRoot t}
      (modeDegree G x+Real.sqrt (a^2+(modeDegreeImbalance G c x)^2)) := by
  let y : V→ℝ := fun i=>colorSign c i*x i
  let d := modeDegree G x
  let b := modeDegreeImbalance G c x
  let k := Real.sqrt (a^2+b^2)
  let z : V→ℝ := b • x+(k+a) • y
  obtain ⟨lx,ly⟩ := two_mode_graph_actions G c x a ap.ne' hn hx reg
  have act : (G.lapMatrix ℝ).mulVec z=(d+k) • z :=
    two_mode_invariant_eigen (G.lapMatrix ℝ) x y d a b lx ly
  have st : |b|<k := by
    change |b|<Real.sqrt (a^2+b^2)
    rw [←Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg b) (lt_add_of_pos_left _ (sq_pos_of_pos ap))
  have hit : ∃ i : V, x i≠0 := by
    by_contra! h
    have e : x=0 := funext h
    rw [e,dotProduct_zero] at hn
    norm_num at hn
  obtain ⟨i,_⟩ := hit
  let _ : Nonempty V := ⟨i⟩
  apply positive_flip_greatest G c z (d+k) act
  exact two_mode_flip_pos c x a b k ap xp st

/-- At a positive normalized adjacency mode, the stronger bound is exact
precisely when each bipartition class has its own constant degree. -/
theorem bipartite_two_mode_eq_iff (c : G.Coloring (Fin 2)) (x : V→ℝ) (a : ℝ)
    (ap : 0<a) (xp : ∀ i,0<x i) (hn : x ⬝ᵥ x=1) (hx : (G.adjMatrix ℝ).mulVec x=a • x) :
    IsGreatest {t : ℝ | (G.lapMatrix ℝ).charpoly.IsRoot t}
      (modeDegree G x+Real.sqrt (a^2+(modeDegreeImbalance G c x)^2))
      ↔ (∀ i j,c i=c j → G.degree i=G.degree j) := by
  constructor
  · intro mx
    exact bipartite_two_mode_eq_degree_classes G c x a ap (fun i=>(xp i).ne') hn hx
      (fun t rt=>mx.2 rt)
  · exact bipartite_two_mode_semiregular_greatest G c x a ap xp hn hx

#print axioms bipartite_two_mode_eq_iff
end LapComplement
