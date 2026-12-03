import LapPairedForkAction

namespace LapComplement

theorem paired_scalar_equal (x a b c : ℝ) (gt : 4<x)
    (h1 : 2*a-c-b=x*a) (h2 : 2*b-c-a=x*b) : a=b := by
  have p : (3-x)*(a-b)=0 := by linear_combination h1-h2
  exact sub_eq_zero.mp ((mul_eq_zero.mp p).resolve_left (by linarith only [gt]))

theorem paired_coord_identity (a c : ℝ) : 2*a-c-a=a-c := by ring

theorem paired_action_equal (f : Fin 5 → ℝ) (h : f 1=f 2) :
    pairedForkAction f=forkAction f := by
  funext i
  fin_cases i
  · rfl
  · change 2*f 1-f 0-f 2=f 1-f 0
    rw [←h]
    exact paired_coord_identity _ _
  · change 2*f 2-f 0-f 1=f 2-f 0
    rw [h]
    exact paired_coord_identity _ _
  · rfl
  · rfl

#print axioms paired_action_equal
end LapComplement
