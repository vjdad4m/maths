import CardinalityElevenTwoTree186Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK186_4_0 : ∀ q∈elevenTwoWires186_4_0, orbitChoiceFast elevenTwoShape186 elevenTwoFix186_4 240 q := by decide +kernel
private theorem elevenTwoOrbitOK186_4_1 : ∀ q∈elevenTwoWires186_4_1, orbitChoiceFast elevenTwoShape186 elevenTwoFix186_4 240 q := by decide +kernel
private theorem elevenTwoOrbitOK186_4_2 : ∀ q∈elevenTwoWires186_4_2, orbitChoiceFast elevenTwoShape186 elevenTwoFix186_4 240 q := by decide +kernel
private theorem elevenTwoOrbitOK186_4_3 : ∀ q∈elevenTwoWires186_4_3, orbitChoiceFast elevenTwoShape186 elevenTwoFix186_4 240 q := by decide +kernel
private theorem elevenTwoOrbitOK186_4_4 : ∀ q∈elevenTwoWires186_4_4, orbitChoiceFast elevenTwoShape186 elevenTwoFix186_4 240 q := by decide +kernel
private theorem elevenTwoOrbitOK186_4Suffix3 : ∀ q∈elevenTwoWires186_4Suffix3, orbitChoiceFast elevenTwoShape186 elevenTwoFix186_4 240 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape186 elevenTwoFix186_4 240 q) elevenTwoWires186_4_3 elevenTwoWires186_4_4 elevenTwoOrbitOK186_4_3 elevenTwoOrbitOK186_4_4
private theorem elevenTwoOrbitOK186_4Suffix2 : ∀ q∈elevenTwoWires186_4Suffix2, orbitChoiceFast elevenTwoShape186 elevenTwoFix186_4 240 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape186 elevenTwoFix186_4 240 q) elevenTwoWires186_4_2 elevenTwoWires186_4Suffix3 elevenTwoOrbitOK186_4_2 elevenTwoOrbitOK186_4Suffix3
private theorem elevenTwoOrbitOK186_4Suffix1 : ∀ q∈elevenTwoWires186_4Suffix1, orbitChoiceFast elevenTwoShape186 elevenTwoFix186_4 240 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape186 elevenTwoFix186_4 240 q) elevenTwoWires186_4_1 elevenTwoWires186_4Suffix2 elevenTwoOrbitOK186_4_1 elevenTwoOrbitOK186_4Suffix2
private theorem elevenTwoOrbitOK186_4Suffix0 : ∀ q∈elevenTwoWires186_4Suffix0, orbitChoiceFast elevenTwoShape186 elevenTwoFix186_4 240 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape186 elevenTwoFix186_4 240 q) elevenTwoWires186_4_0 elevenTwoWires186_4Suffix1 elevenTwoOrbitOK186_4_0 elevenTwoOrbitOK186_4Suffix1

theorem elevenTwoOrbitOK186_4 : ∀ q∈elevenTwoWires186_4, orbitChoiceValid elevenTwoShape186 elevenTwoFix186_4 240 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape186 elevenTwoFix186_4 240 q (by decide +kernel) (elevenTwoOrbitOK186_4Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
