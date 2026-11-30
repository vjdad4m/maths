import CardinalityElevenTwoTree127Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK127_33_0 : ∀ q∈elevenTwoWires127_33_0, orbitChoiceFast elevenTwoShape127 elevenTwoFix127_33 81 q := by decide +kernel

theorem elevenTwoOrbitOK127_33 : ∀ q∈elevenTwoWires127_33, orbitChoiceValid elevenTwoShape127 elevenTwoFix127_33 81 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape127 elevenTwoFix127_33 81 q (by decide +kernel) (elevenTwoOrbitOK127_33_0 q hq)

end UnionClosedBoundary.FiniteMask
