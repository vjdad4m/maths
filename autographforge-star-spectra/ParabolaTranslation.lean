import CyclicParabolaLabels

namespace LapComplement

theorem parabolic_det_translate (k a b c : ℕ) :
    lineDet (paraPoint (k+a)) (paraPoint (k+b)) (paraPoint (k+c)) =
      lineDet (paraPoint a) (paraPoint b) (paraPoint c) := by
  rw [lineDet_parabolic,lineDet_parabolic]
  simp only [Nat.cast_add]
  ring

#print axioms parabolic_det_translate
end LapComplement
