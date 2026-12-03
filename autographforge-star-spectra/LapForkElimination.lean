import LapForkEigen

namespace LapComplement

theorem fork_elimination (x c a b d e : ℝ)
    (q0 : (3-x)*c-a-b-d=0)
    (q1 : (1-x)*a-c=0)
    (q2 : (1-x)*b-c=0)
    (q3 : (2-x)*d-c-e=0)
    (q4 : (1-x)*e-d=0) :
    x*forkCubic x*e=0 := by
  unfold forkCubic
  linear_combination (1-x)*q0+q1+q2+((1-x)*(3-x)-2)*q3+
      (((1-x)*(3-x)-2)*(2-x)-(1-x))*q4

theorem fork_elimination_coordinates (x c a b d e : ℝ)
    (h0 : 3*c-a-b-d=x*c) (h1 : a-c=x*a) (h2 : b-c=x*b)
    (h3 : 2*d-c-e=x*d) (h4 : e-d=x*e) :
    x*forkCubic x*e=0 := by
  apply fork_elimination x c a b d e <;> first
  | linear_combination h0
  | linear_combination h1
  | linear_combination h2
  | linear_combination h3
  | linear_combination h4

theorem fork_elimination_nonzero (x c a b d e : ℝ) (gt : 4<x)
    (h0 : 3*c-a-b-d=x*c) (h1 : a-c=x*a) (h2 : b-c=x*b)
    (h3 : 2*d-c-e=x*d) (h4 : e-d=x*e) :
    forkCubic x=0 ∨ (c=0 ∧ a=0 ∧ b=0 ∧ d=0 ∧ e=0) := by
  by_cases en : e=0
  · have dn : d=0 := by rw [en] at h4; linarith only [h4]
    have cn : c=0 := by rw [en,dn] at h3; linarith only [h3]
    have q1 : (1-x)*a=0 := by linear_combination h1+cn
    have q2 : (1-x)*b=0 := by linear_combination h2+cn
    have nz : 1-x≠0 := by linarith only [gt]
    exact Or.inr ⟨cn,(mul_eq_zero.mp q1).resolve_left nz,(mul_eq_zero.mp q2).resolve_left nz,dn,en⟩
  · have z := fork_elimination_coordinates x c a b d e h0 h1 h2 h3 h4
    exact Or.inl ((mul_eq_zero.mp ((mul_eq_zero.mp z).resolve_right en)).resolve_left (by linarith only [gt]))

#print axioms fork_elimination
end LapComplement
