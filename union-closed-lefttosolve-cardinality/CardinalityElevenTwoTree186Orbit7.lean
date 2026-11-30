import CardinalityElevenTwoTree186Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK186_7_0 : ∀ q∈elevenTwoWires186_7_0, orbitChoiceFast elevenTwoShape186 elevenTwoFix186_7 400 q := by decide +kernel
private theorem elevenTwoOrbitOK186_7_1 : ∀ q∈elevenTwoWires186_7_1, orbitChoiceFast elevenTwoShape186 elevenTwoFix186_7 400 q := by decide +kernel
private theorem elevenTwoOrbitOK186_7_2 : ∀ q∈elevenTwoWires186_7_2, orbitChoiceFast elevenTwoShape186 elevenTwoFix186_7 400 q := by decide +kernel
private theorem elevenTwoOrbitOK186_7Suffix1 : ∀ q∈elevenTwoWires186_7Suffix1, orbitChoiceFast elevenTwoShape186 elevenTwoFix186_7 400 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape186 elevenTwoFix186_7 400 q) elevenTwoWires186_7_1 elevenTwoWires186_7_2 elevenTwoOrbitOK186_7_1 elevenTwoOrbitOK186_7_2
private theorem elevenTwoOrbitOK186_7Suffix0 : ∀ q∈elevenTwoWires186_7Suffix0, orbitChoiceFast elevenTwoShape186 elevenTwoFix186_7 400 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape186 elevenTwoFix186_7 400 q) elevenTwoWires186_7_0 elevenTwoWires186_7Suffix1 elevenTwoOrbitOK186_7_0 elevenTwoOrbitOK186_7Suffix1

theorem elevenTwoOrbitOK186_7 : ∀ q∈elevenTwoWires186_7, orbitChoiceValid elevenTwoShape186 elevenTwoFix186_7 400 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape186 elevenTwoFix186_7 400 q (by decide +kernel) (elevenTwoOrbitOK186_7Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
