import CardinalityElevenTwoTree58Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK58_1_0 : ∀ q∈elevenTwoWires58_1_0, orbitChoiceFast elevenTwoShape58 elevenTwoFix58_1 388 q := by decide +kernel

theorem elevenTwoOrbitOK58_1 : ∀ q∈elevenTwoWires58_1, orbitChoiceValid elevenTwoShape58 elevenTwoFix58_1 388 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape58 elevenTwoFix58_1 388 q (by decide +kernel) (elevenTwoOrbitOK58_1_0 q hq)

end UnionClosedBoundary.FiniteMask
