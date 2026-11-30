import CardinalityElevenTwoTree186Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK186_3_0 : ∀ q∈elevenTwoWires186_3_0, orbitChoiceFast elevenTwoShape186 elevenTwoFix186_3 112 q := by decide +kernel
private theorem elevenTwoOrbitOK186_3_1 : ∀ q∈elevenTwoWires186_3_1, orbitChoiceFast elevenTwoShape186 elevenTwoFix186_3 112 q := by decide +kernel
private theorem elevenTwoOrbitOK186_3_2 : ∀ q∈elevenTwoWires186_3_2, orbitChoiceFast elevenTwoShape186 elevenTwoFix186_3 112 q := by decide +kernel
private theorem elevenTwoOrbitOK186_3_3 : ∀ q∈elevenTwoWires186_3_3, orbitChoiceFast elevenTwoShape186 elevenTwoFix186_3 112 q := by decide +kernel
private theorem elevenTwoOrbitOK186_3_4 : ∀ q∈elevenTwoWires186_3_4, orbitChoiceFast elevenTwoShape186 elevenTwoFix186_3 112 q := by decide +kernel
private theorem elevenTwoOrbitOK186_3Suffix3 : ∀ q∈elevenTwoWires186_3Suffix3, orbitChoiceFast elevenTwoShape186 elevenTwoFix186_3 112 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape186 elevenTwoFix186_3 112 q) elevenTwoWires186_3_3 elevenTwoWires186_3_4 elevenTwoOrbitOK186_3_3 elevenTwoOrbitOK186_3_4
private theorem elevenTwoOrbitOK186_3Suffix2 : ∀ q∈elevenTwoWires186_3Suffix2, orbitChoiceFast elevenTwoShape186 elevenTwoFix186_3 112 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape186 elevenTwoFix186_3 112 q) elevenTwoWires186_3_2 elevenTwoWires186_3Suffix3 elevenTwoOrbitOK186_3_2 elevenTwoOrbitOK186_3Suffix3
private theorem elevenTwoOrbitOK186_3Suffix1 : ∀ q∈elevenTwoWires186_3Suffix1, orbitChoiceFast elevenTwoShape186 elevenTwoFix186_3 112 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape186 elevenTwoFix186_3 112 q) elevenTwoWires186_3_1 elevenTwoWires186_3Suffix2 elevenTwoOrbitOK186_3_1 elevenTwoOrbitOK186_3Suffix2
private theorem elevenTwoOrbitOK186_3Suffix0 : ∀ q∈elevenTwoWires186_3Suffix0, orbitChoiceFast elevenTwoShape186 elevenTwoFix186_3 112 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape186 elevenTwoFix186_3 112 q) elevenTwoWires186_3_0 elevenTwoWires186_3Suffix1 elevenTwoOrbitOK186_3_0 elevenTwoOrbitOK186_3Suffix1

theorem elevenTwoOrbitOK186_3 : ∀ q∈elevenTwoWires186_3, orbitChoiceValid elevenTwoShape186 elevenTwoFix186_3 112 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape186 elevenTwoFix186_3 112 q (by decide +kernel) (elevenTwoOrbitOK186_3Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
