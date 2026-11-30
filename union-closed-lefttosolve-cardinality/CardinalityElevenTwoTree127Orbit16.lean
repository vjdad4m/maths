import CardinalityElevenTwoTree127Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK127_16_0 : ∀ q∈elevenTwoWires127_16_0, orbitChoiceFast elevenTwoShape127 elevenTwoFix127_16 1636 q := by decide +kernel
private theorem elevenTwoOrbitOK127_16_1 : ∀ q∈elevenTwoWires127_16_1, orbitChoiceFast elevenTwoShape127 elevenTwoFix127_16 1636 q := by decide +kernel
private theorem elevenTwoOrbitOK127_16_2 : ∀ q∈elevenTwoWires127_16_2, orbitChoiceFast elevenTwoShape127 elevenTwoFix127_16 1636 q := by decide +kernel
private theorem elevenTwoOrbitOK127_16Suffix1 : ∀ q∈elevenTwoWires127_16Suffix1, orbitChoiceFast elevenTwoShape127 elevenTwoFix127_16 1636 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape127 elevenTwoFix127_16 1636 q) elevenTwoWires127_16_1 elevenTwoWires127_16_2 elevenTwoOrbitOK127_16_1 elevenTwoOrbitOK127_16_2
private theorem elevenTwoOrbitOK127_16Suffix0 : ∀ q∈elevenTwoWires127_16Suffix0, orbitChoiceFast elevenTwoShape127 elevenTwoFix127_16 1636 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape127 elevenTwoFix127_16 1636 q) elevenTwoWires127_16_0 elevenTwoWires127_16Suffix1 elevenTwoOrbitOK127_16_0 elevenTwoOrbitOK127_16Suffix1

theorem elevenTwoOrbitOK127_16 : ∀ q∈elevenTwoWires127_16, orbitChoiceValid elevenTwoShape127 elevenTwoFix127_16 1636 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape127 elevenTwoFix127_16 1636 q (by decide +kernel) (elevenTwoOrbitOK127_16Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
