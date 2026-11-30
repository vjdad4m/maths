import CardinalityElevenTwoTree103Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK103_1_0 : ∀ q∈elevenTwoWires103_1_0, orbitChoiceFast elevenTwoShape103 elevenTwoFix103_1 1540 q := by decide +kernel

theorem elevenTwoOrbitOK103_1 : ∀ q∈elevenTwoWires103_1, orbitChoiceValid elevenTwoShape103 elevenTwoFix103_1 1540 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape103 elevenTwoFix103_1 1540 q (by decide +kernel) (elevenTwoOrbitOK103_1_0 q hq)

end UnionClosedBoundary.FiniteMask
