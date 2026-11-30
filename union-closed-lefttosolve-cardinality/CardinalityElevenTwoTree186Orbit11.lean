import CardinalityElevenTwoTree186Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK186_11_0 : ∀ q∈elevenTwoWires186_11_0, orbitChoiceFast elevenTwoShape186 elevenTwoFix186_11 432 q := by decide +kernel
private theorem elevenTwoOrbitOK186_11_1 : ∀ q∈elevenTwoWires186_11_1, orbitChoiceFast elevenTwoShape186 elevenTwoFix186_11 432 q := by decide +kernel
private theorem elevenTwoOrbitOK186_11_2 : ∀ q∈elevenTwoWires186_11_2, orbitChoiceFast elevenTwoShape186 elevenTwoFix186_11 432 q := by decide +kernel
private theorem elevenTwoOrbitOK186_11Suffix1 : ∀ q∈elevenTwoWires186_11Suffix1, orbitChoiceFast elevenTwoShape186 elevenTwoFix186_11 432 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape186 elevenTwoFix186_11 432 q) elevenTwoWires186_11_1 elevenTwoWires186_11_2 elevenTwoOrbitOK186_11_1 elevenTwoOrbitOK186_11_2
private theorem elevenTwoOrbitOK186_11Suffix0 : ∀ q∈elevenTwoWires186_11Suffix0, orbitChoiceFast elevenTwoShape186 elevenTwoFix186_11 432 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape186 elevenTwoFix186_11 432 q) elevenTwoWires186_11_0 elevenTwoWires186_11Suffix1 elevenTwoOrbitOK186_11_0 elevenTwoOrbitOK186_11Suffix1

theorem elevenTwoOrbitOK186_11 : ∀ q∈elevenTwoWires186_11, orbitChoiceValid elevenTwoShape186 elevenTwoFix186_11 432 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape186 elevenTwoFix186_11 432 q (by decide +kernel) (elevenTwoOrbitOK186_11Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
