import CardinalityElevenTwoTree186Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK186_10_0 : ∀ q∈elevenTwoWires186_10_0, orbitChoiceFast elevenTwoShape186 elevenTwoFix186_10 400 q := by decide +kernel
private theorem elevenTwoOrbitOK186_10_1 : ∀ q∈elevenTwoWires186_10_1, orbitChoiceFast elevenTwoShape186 elevenTwoFix186_10 400 q := by decide +kernel
private theorem elevenTwoOrbitOK186_10_2 : ∀ q∈elevenTwoWires186_10_2, orbitChoiceFast elevenTwoShape186 elevenTwoFix186_10 400 q := by decide +kernel
private theorem elevenTwoOrbitOK186_10Suffix1 : ∀ q∈elevenTwoWires186_10Suffix1, orbitChoiceFast elevenTwoShape186 elevenTwoFix186_10 400 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape186 elevenTwoFix186_10 400 q) elevenTwoWires186_10_1 elevenTwoWires186_10_2 elevenTwoOrbitOK186_10_1 elevenTwoOrbitOK186_10_2
private theorem elevenTwoOrbitOK186_10Suffix0 : ∀ q∈elevenTwoWires186_10Suffix0, orbitChoiceFast elevenTwoShape186 elevenTwoFix186_10 400 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape186 elevenTwoFix186_10 400 q) elevenTwoWires186_10_0 elevenTwoWires186_10Suffix1 elevenTwoOrbitOK186_10_0 elevenTwoOrbitOK186_10Suffix1

theorem elevenTwoOrbitOK186_10 : ∀ q∈elevenTwoWires186_10, orbitChoiceValid elevenTwoShape186 elevenTwoFix186_10 400 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape186 elevenTwoFix186_10 400 q (by decide +kernel) (elevenTwoOrbitOK186_10Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
