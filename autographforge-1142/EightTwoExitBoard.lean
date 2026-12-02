import EightTwoExitResolution
import EightTwoExitOrigins

/-! Exhaustiveness follows by replaying the pure resolution certificate. -/
namespace CubicAttachment.EightTwoExit

theorem board_exhaustive (w : Word) (h : BoardOK w) : BoardWords w := by
  by_contra hn
  exact contradiction_of_inputs w (all_origins w h hn)

#print axioms board_exhaustive
end CubicAttachment.EightTwoExit
