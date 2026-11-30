import CardinalityElevenTwoTree127Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK127_8_0 : ∀ q∈elevenTwoWires127_8_0, orbitChoiceFast elevenTwoShape127 elevenTwoFix127_8 1612 q := by decide +kernel
private theorem elevenTwoOrbitOK127_8_1 : ∀ q∈elevenTwoWires127_8_1, orbitChoiceFast elevenTwoShape127 elevenTwoFix127_8 1612 q := by decide +kernel
private theorem elevenTwoOrbitOK127_8_2 : ∀ q∈elevenTwoWires127_8_2, orbitChoiceFast elevenTwoShape127 elevenTwoFix127_8 1612 q := by decide +kernel
private theorem elevenTwoOrbitOK127_8Suffix1 : ∀ q∈elevenTwoWires127_8Suffix1, orbitChoiceFast elevenTwoShape127 elevenTwoFix127_8 1612 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape127 elevenTwoFix127_8 1612 q) elevenTwoWires127_8_1 elevenTwoWires127_8_2 elevenTwoOrbitOK127_8_1 elevenTwoOrbitOK127_8_2
private theorem elevenTwoOrbitOK127_8Suffix0 : ∀ q∈elevenTwoWires127_8Suffix0, orbitChoiceFast elevenTwoShape127 elevenTwoFix127_8 1612 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape127 elevenTwoFix127_8 1612 q) elevenTwoWires127_8_0 elevenTwoWires127_8Suffix1 elevenTwoOrbitOK127_8_0 elevenTwoOrbitOK127_8Suffix1

theorem elevenTwoOrbitOK127_8 : ∀ q∈elevenTwoWires127_8, orbitChoiceValid elevenTwoShape127 elevenTwoFix127_8 1612 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape127 elevenTwoFix127_8 1612 q (by decide +kernel) (elevenTwoOrbitOK127_8Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
