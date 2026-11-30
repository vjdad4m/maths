import CardinalityElevenTwoTree127Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK127_5_0 : ∀ q∈elevenTwoWires127_5_0, orbitChoiceFast elevenTwoShape127 elevenTwoFix127_5 13 q := by decide +kernel
private theorem elevenTwoOrbitOK127_5_1 : ∀ q∈elevenTwoWires127_5_1, orbitChoiceFast elevenTwoShape127 elevenTwoFix127_5 13 q := by decide +kernel
private theorem elevenTwoOrbitOK127_5_2 : ∀ q∈elevenTwoWires127_5_2, orbitChoiceFast elevenTwoShape127 elevenTwoFix127_5 13 q := by decide +kernel
private theorem elevenTwoOrbitOK127_5Suffix1 : ∀ q∈elevenTwoWires127_5Suffix1, orbitChoiceFast elevenTwoShape127 elevenTwoFix127_5 13 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape127 elevenTwoFix127_5 13 q) elevenTwoWires127_5_1 elevenTwoWires127_5_2 elevenTwoOrbitOK127_5_1 elevenTwoOrbitOK127_5_2
private theorem elevenTwoOrbitOK127_5Suffix0 : ∀ q∈elevenTwoWires127_5Suffix0, orbitChoiceFast elevenTwoShape127 elevenTwoFix127_5 13 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape127 elevenTwoFix127_5 13 q) elevenTwoWires127_5_0 elevenTwoWires127_5Suffix1 elevenTwoOrbitOK127_5_0 elevenTwoOrbitOK127_5Suffix1

theorem elevenTwoOrbitOK127_5 : ∀ q∈elevenTwoWires127_5, orbitChoiceValid elevenTwoShape127 elevenTwoFix127_5 13 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape127 elevenTwoFix127_5 13 q (by decide +kernel) (elevenTwoOrbitOK127_5Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
