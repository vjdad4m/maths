import CardinalityElevenTwoTree186Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK186_1_0 : ∀ q∈elevenTwoWires186_1_0, orbitChoiceFast elevenTwoShape186 elevenTwoFix186_1 50 q := by decide +kernel
private theorem elevenTwoOrbitOK186_1_1 : ∀ q∈elevenTwoWires186_1_1, orbitChoiceFast elevenTwoShape186 elevenTwoFix186_1 50 q := by decide +kernel
private theorem elevenTwoOrbitOK186_1_2 : ∀ q∈elevenTwoWires186_1_2, orbitChoiceFast elevenTwoShape186 elevenTwoFix186_1 50 q := by decide +kernel
private theorem elevenTwoOrbitOK186_1_3 : ∀ q∈elevenTwoWires186_1_3, orbitChoiceFast elevenTwoShape186 elevenTwoFix186_1 50 q := by decide +kernel
private theorem elevenTwoOrbitOK186_1_4 : ∀ q∈elevenTwoWires186_1_4, orbitChoiceFast elevenTwoShape186 elevenTwoFix186_1 50 q := by decide +kernel
private theorem elevenTwoOrbitOK186_1_5 : ∀ q∈elevenTwoWires186_1_5, orbitChoiceFast elevenTwoShape186 elevenTwoFix186_1 50 q := by decide +kernel
private theorem elevenTwoOrbitOK186_1Suffix4 : ∀ q∈elevenTwoWires186_1Suffix4, orbitChoiceFast elevenTwoShape186 elevenTwoFix186_1 50 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape186 elevenTwoFix186_1 50 q) elevenTwoWires186_1_4 elevenTwoWires186_1_5 elevenTwoOrbitOK186_1_4 elevenTwoOrbitOK186_1_5
private theorem elevenTwoOrbitOK186_1Suffix3 : ∀ q∈elevenTwoWires186_1Suffix3, orbitChoiceFast elevenTwoShape186 elevenTwoFix186_1 50 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape186 elevenTwoFix186_1 50 q) elevenTwoWires186_1_3 elevenTwoWires186_1Suffix4 elevenTwoOrbitOK186_1_3 elevenTwoOrbitOK186_1Suffix4
private theorem elevenTwoOrbitOK186_1Suffix2 : ∀ q∈elevenTwoWires186_1Suffix2, orbitChoiceFast elevenTwoShape186 elevenTwoFix186_1 50 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape186 elevenTwoFix186_1 50 q) elevenTwoWires186_1_2 elevenTwoWires186_1Suffix3 elevenTwoOrbitOK186_1_2 elevenTwoOrbitOK186_1Suffix3
private theorem elevenTwoOrbitOK186_1Suffix1 : ∀ q∈elevenTwoWires186_1Suffix1, orbitChoiceFast elevenTwoShape186 elevenTwoFix186_1 50 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape186 elevenTwoFix186_1 50 q) elevenTwoWires186_1_1 elevenTwoWires186_1Suffix2 elevenTwoOrbitOK186_1_1 elevenTwoOrbitOK186_1Suffix2
private theorem elevenTwoOrbitOK186_1Suffix0 : ∀ q∈elevenTwoWires186_1Suffix0, orbitChoiceFast elevenTwoShape186 elevenTwoFix186_1 50 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape186 elevenTwoFix186_1 50 q) elevenTwoWires186_1_0 elevenTwoWires186_1Suffix1 elevenTwoOrbitOK186_1_0 elevenTwoOrbitOK186_1Suffix1

theorem elevenTwoOrbitOK186_1 : ∀ q∈elevenTwoWires186_1, orbitChoiceValid elevenTwoShape186 elevenTwoFix186_1 50 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape186 elevenTwoFix186_1 50 q (by decide +kernel) (elevenTwoOrbitOK186_1Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
