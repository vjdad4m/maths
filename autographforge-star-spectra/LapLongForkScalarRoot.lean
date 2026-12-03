import LapLongForkElimination

namespace LapComplement

theorem long_fork_elimination_nonzero (x c a b d e f : ℝ) (gt : 4<x)
    (h0 : 3*c-a-b-d=x*c) (h1 : a-c=x*a) (h2 : b-c=x*b)
    (h3 : 2*d-c-e=x*d) (h4 : 2*e-d-f=x*e) (h5 : f-e=x*f) :
    longForkCubic x=0 ∨ (c=0 ∧ a=0 ∧ b=0 ∧ d=0 ∧ e=0 ∧ f=0) := by
  by_cases fn : f=0
  · have en : e=0 := by rw [fn] at h5; linarith only [h5]
    have dn : d=0 := by rw [fn,en] at h4; linarith only [h4]
    have cn : c=0 := by rw [en,dn] at h3; linarith only [h3]
    have q1 : (1-x)*a=0 := by linear_combination h1+cn
    have q2 : (1-x)*b=0 := by linear_combination h2+cn
    have nz : 1-x≠0 := by linarith only [gt]
    exact Or.inr ⟨cn,(mul_eq_zero.mp q1).resolve_left nz,(mul_eq_zero.mp q2).resolve_left nz,dn,en,fn⟩
  · have z := long_fork_scalar_elimination x c a b d e f
      (by linear_combination h0) (by linear_combination h1) (by linear_combination h2)
      (by linear_combination h3) (by linear_combination h4) (by linear_combination h5)
    rw [neg_eq_zero] at z
    have p := (mul_eq_zero.mp z).resolve_right fn
    have nz : x*(x-3)≠0 := mul_ne_zero (by linarith only [gt]) (by linarith only [gt])
    exact Or.inl ((mul_eq_zero.mp p).resolve_left nz)

#print axioms long_fork_elimination_nonzero
end LapComplement
