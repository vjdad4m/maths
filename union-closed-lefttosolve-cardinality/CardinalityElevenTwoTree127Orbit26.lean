import CardinalityElevenTwoTree127Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK127_26_0 : ∀ q∈elevenTwoWires127_26_0, orbitChoiceFast elevenTwoShape127 elevenTwoFix127_26 204 q := by decide +kernel
private theorem elevenTwoOrbitOK127_26_1 : ∀ q∈elevenTwoWires127_26_1, orbitChoiceFast elevenTwoShape127 elevenTwoFix127_26 204 q := by decide +kernel
private theorem elevenTwoOrbitOK127_26_2 : ∀ q∈elevenTwoWires127_26_2, orbitChoiceFast elevenTwoShape127 elevenTwoFix127_26 204 q := by decide +kernel
private theorem elevenTwoOrbitOK127_26Suffix1 : ∀ q∈elevenTwoWires127_26Suffix1, orbitChoiceFast elevenTwoShape127 elevenTwoFix127_26 204 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape127 elevenTwoFix127_26 204 q) elevenTwoWires127_26_1 elevenTwoWires127_26_2 elevenTwoOrbitOK127_26_1 elevenTwoOrbitOK127_26_2
private theorem elevenTwoOrbitOK127_26Suffix0 : ∀ q∈elevenTwoWires127_26Suffix0, orbitChoiceFast elevenTwoShape127 elevenTwoFix127_26 204 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape127 elevenTwoFix127_26 204 q) elevenTwoWires127_26_0 elevenTwoWires127_26Suffix1 elevenTwoOrbitOK127_26_0 elevenTwoOrbitOK127_26Suffix1

theorem elevenTwoOrbitOK127_26 : ∀ q∈elevenTwoWires127_26, orbitChoiceValid elevenTwoShape127 elevenTwoFix127_26 204 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape127 elevenTwoFix127_26 204 q (by decide +kernel) (elevenTwoOrbitOK127_26Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
