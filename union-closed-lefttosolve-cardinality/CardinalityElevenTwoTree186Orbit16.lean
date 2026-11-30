import CardinalityElevenTwoTree186Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK186_16_0 : ∀ q∈elevenTwoWires186_16_0, orbitChoiceFast elevenTwoShape186 elevenTwoFix186_16 208 q := by decide +kernel
private theorem elevenTwoOrbitOK186_16_1 : ∀ q∈elevenTwoWires186_16_1, orbitChoiceFast elevenTwoShape186 elevenTwoFix186_16 208 q := by decide +kernel
private theorem elevenTwoOrbitOK186_16_2 : ∀ q∈elevenTwoWires186_16_2, orbitChoiceFast elevenTwoShape186 elevenTwoFix186_16 208 q := by decide +kernel
private theorem elevenTwoOrbitOK186_16Suffix1 : ∀ q∈elevenTwoWires186_16Suffix1, orbitChoiceFast elevenTwoShape186 elevenTwoFix186_16 208 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape186 elevenTwoFix186_16 208 q) elevenTwoWires186_16_1 elevenTwoWires186_16_2 elevenTwoOrbitOK186_16_1 elevenTwoOrbitOK186_16_2
private theorem elevenTwoOrbitOK186_16Suffix0 : ∀ q∈elevenTwoWires186_16Suffix0, orbitChoiceFast elevenTwoShape186 elevenTwoFix186_16 208 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape186 elevenTwoFix186_16 208 q) elevenTwoWires186_16_0 elevenTwoWires186_16Suffix1 elevenTwoOrbitOK186_16_0 elevenTwoOrbitOK186_16Suffix1

theorem elevenTwoOrbitOK186_16 : ∀ q∈elevenTwoWires186_16, orbitChoiceValid elevenTwoShape186 elevenTwoFix186_16 208 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape186 elevenTwoFix186_16 208 q (by decide +kernel) (elevenTwoOrbitOK186_16Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
