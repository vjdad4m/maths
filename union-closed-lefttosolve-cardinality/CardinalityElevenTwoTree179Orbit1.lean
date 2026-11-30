import CardinalityElevenTwoTree179Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK179_1_0 : ∀ q∈elevenTwoWires179_1_0, orbitChoiceFast elevenTwoShape179 elevenTwoFix179_1 50 q := by decide +kernel

theorem elevenTwoOrbitOK179_1 : ∀ q∈elevenTwoWires179_1, orbitChoiceValid elevenTwoShape179 elevenTwoFix179_1 50 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape179 elevenTwoFix179_1 50 q (by decide +kernel) (elevenTwoOrbitOK179_1_0 q hq)

end UnionClosedBoundary.FiniteMask
