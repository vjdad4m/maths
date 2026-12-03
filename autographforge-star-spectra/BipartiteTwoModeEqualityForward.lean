import BipartiteTwoModeForms
import BipartiteTwoModeMaximizer
import BipartiteTwoModeCoordinate

open Finset Matrix Polynomial SimpleGraph
namespace LapComplement
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem add_sign_ne_zero {a b k e : ℝ} (ha : 0<a) (kn : |b|<k)
    (sg : e=1 ∨ e= -1) : b+(k+a)*e≠0 := by
  have st := abs_lt.mp kn
  intro q
  rcases sg with r|r <;> rw [r] at q <;> linarith

/-- Equality in the strengthened bound for a positive eigenvalue and a
nowhere-zero adjacency mode forces constant degree in each color class. -/
theorem bipartite_two_mode_eq_degree_classes (c : G.Coloring (Fin 2)) (x : V→ℝ) (a : ℝ)
    (ap : 0<a) (hp : ∀ i,x i≠0) (hn : x ⬝ᵥ x=1)
    (hx : (G.adjMatrix ℝ).mulVec x=a • x)
    (ub : ∀ t : ℝ,(G.lapMatrix ℝ).charpoly.IsRoot t →
      t≤modeDegree G x+Real.sqrt (a^2+(modeDegreeImbalance G c x)^2)) :
    ∀ i j : V, c i=c j → G.degree i=G.degree j := by
  obtain ⟨y,sy,orth,rev,xx,yy,xy,yx,hy⟩ := bipartite_modes G c x a ap.ne' hn hx
  let d := modeDegree G x
  let b := modeDegreeImbalance G c x
  let k := Real.sqrt (a^2+b^2)
  have st : |b|<k := by
    change |b|<Real.sqrt (a^2+b^2)
    rw [←Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg b) (lt_add_of_pos_left _ (sq_pos_of_pos ap))
  have ev : (G.lapMatrix ℝ).mulVec (b • x+(k+a) • y)=(d+k) • (b • x+(k+a) • y) :=
    two_mode_maximizer (G.lapMatrix ℝ) x y d a b (G.isHermitian_lapMatrix (R:=ℝ))
      hn sy orth rev xx yy xy yx ub
  rw [hy] at ev
  intro i j ij
  have ei := two_mode_degree_equation G c x hx ev i (hp i)
  have ej := two_mode_degree_equation G c x hx ev j (hp j)
  have es : colorSign c i=colorSign c j := by unfold colorSign; rw [ij]
  rw [←es] at ej
  have sg : colorSign c i=1 ∨ colorSign c i= -1 := by
    unfold colorSign
    split <;> simp
  have no := add_sign_ne_zero ap st sg
  have er : (G.degree i:ℝ)=(G.degree j:ℝ) := mul_right_cancel₀ no (ei.trans ej.symm)
  exact_mod_cast er

#print axioms bipartite_two_mode_eq_degree_classes
end LapComplement
