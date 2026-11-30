import CardinalityElevenTwoTree58Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK58_2_0 : ∀ q∈elevenTwoWires58_2_0, orbitChoiceFast elevenTwoShape58 elevenTwoFix58_2 385 q := by decide +kernel

theorem elevenTwoOrbitOK58_2 : ∀ q∈elevenTwoWires58_2, orbitChoiceValid elevenTwoShape58 elevenTwoFix58_2 385 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape58 elevenTwoFix58_2 385 q (by decide +kernel) (elevenTwoOrbitOK58_2_0 q hq)

end UnionClosedBoundary.FiniteMask
