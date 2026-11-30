import CardinalityElevenTwoTree186Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK186_15_0 : ∀ q∈elevenTwoWires186_15_0, orbitChoiceFast elevenTwoShape186 elevenTwoFix186_15 464 q := by decide +kernel
private theorem elevenTwoOrbitOK186_15_1 : ∀ q∈elevenTwoWires186_15_1, orbitChoiceFast elevenTwoShape186 elevenTwoFix186_15 464 q := by decide +kernel
private theorem elevenTwoOrbitOK186_15_2 : ∀ q∈elevenTwoWires186_15_2, orbitChoiceFast elevenTwoShape186 elevenTwoFix186_15 464 q := by decide +kernel
private theorem elevenTwoOrbitOK186_15Suffix1 : ∀ q∈elevenTwoWires186_15Suffix1, orbitChoiceFast elevenTwoShape186 elevenTwoFix186_15 464 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape186 elevenTwoFix186_15 464 q) elevenTwoWires186_15_1 elevenTwoWires186_15_2 elevenTwoOrbitOK186_15_1 elevenTwoOrbitOK186_15_2
private theorem elevenTwoOrbitOK186_15Suffix0 : ∀ q∈elevenTwoWires186_15Suffix0, orbitChoiceFast elevenTwoShape186 elevenTwoFix186_15 464 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape186 elevenTwoFix186_15 464 q) elevenTwoWires186_15_0 elevenTwoWires186_15Suffix1 elevenTwoOrbitOK186_15_0 elevenTwoOrbitOK186_15Suffix1

theorem elevenTwoOrbitOK186_15 : ∀ q∈elevenTwoWires186_15, orbitChoiceValid elevenTwoShape186 elevenTwoFix186_15 464 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape186 elevenTwoFix186_15 464 q (by decide +kernel) (elevenTwoOrbitOK186_15Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
