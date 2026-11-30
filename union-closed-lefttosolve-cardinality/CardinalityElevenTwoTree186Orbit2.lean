import CardinalityElevenTwoTree186Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK186_2_0 : ∀ q∈elevenTwoWires186_2_0, orbitChoiceFast elevenTwoShape186 elevenTwoFix186_2 114 q := by decide +kernel
private theorem elevenTwoOrbitOK186_2_1 : ∀ q∈elevenTwoWires186_2_1, orbitChoiceFast elevenTwoShape186 elevenTwoFix186_2 114 q := by decide +kernel
private theorem elevenTwoOrbitOK186_2_2 : ∀ q∈elevenTwoWires186_2_2, orbitChoiceFast elevenTwoShape186 elevenTwoFix186_2 114 q := by decide +kernel
private theorem elevenTwoOrbitOK186_2_3 : ∀ q∈elevenTwoWires186_2_3, orbitChoiceFast elevenTwoShape186 elevenTwoFix186_2 114 q := by decide +kernel
private theorem elevenTwoOrbitOK186_2_4 : ∀ q∈elevenTwoWires186_2_4, orbitChoiceFast elevenTwoShape186 elevenTwoFix186_2 114 q := by decide +kernel
private theorem elevenTwoOrbitOK186_2_5 : ∀ q∈elevenTwoWires186_2_5, orbitChoiceFast elevenTwoShape186 elevenTwoFix186_2 114 q := by decide +kernel
private theorem elevenTwoOrbitOK186_2_6 : ∀ q∈elevenTwoWires186_2_6, orbitChoiceFast elevenTwoShape186 elevenTwoFix186_2 114 q := by decide +kernel
private theorem elevenTwoOrbitOK186_2_7 : ∀ q∈elevenTwoWires186_2_7, orbitChoiceFast elevenTwoShape186 elevenTwoFix186_2 114 q := by decide +kernel
private theorem elevenTwoOrbitOK186_2_8 : ∀ q∈elevenTwoWires186_2_8, orbitChoiceFast elevenTwoShape186 elevenTwoFix186_2 114 q := by decide +kernel
private theorem elevenTwoOrbitOK186_2Suffix7 : ∀ q∈elevenTwoWires186_2Suffix7, orbitChoiceFast elevenTwoShape186 elevenTwoFix186_2 114 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape186 elevenTwoFix186_2 114 q) elevenTwoWires186_2_7 elevenTwoWires186_2_8 elevenTwoOrbitOK186_2_7 elevenTwoOrbitOK186_2_8
private theorem elevenTwoOrbitOK186_2Suffix6 : ∀ q∈elevenTwoWires186_2Suffix6, orbitChoiceFast elevenTwoShape186 elevenTwoFix186_2 114 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape186 elevenTwoFix186_2 114 q) elevenTwoWires186_2_6 elevenTwoWires186_2Suffix7 elevenTwoOrbitOK186_2_6 elevenTwoOrbitOK186_2Suffix7
private theorem elevenTwoOrbitOK186_2Suffix5 : ∀ q∈elevenTwoWires186_2Suffix5, orbitChoiceFast elevenTwoShape186 elevenTwoFix186_2 114 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape186 elevenTwoFix186_2 114 q) elevenTwoWires186_2_5 elevenTwoWires186_2Suffix6 elevenTwoOrbitOK186_2_5 elevenTwoOrbitOK186_2Suffix6
private theorem elevenTwoOrbitOK186_2Suffix4 : ∀ q∈elevenTwoWires186_2Suffix4, orbitChoiceFast elevenTwoShape186 elevenTwoFix186_2 114 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape186 elevenTwoFix186_2 114 q) elevenTwoWires186_2_4 elevenTwoWires186_2Suffix5 elevenTwoOrbitOK186_2_4 elevenTwoOrbitOK186_2Suffix5
private theorem elevenTwoOrbitOK186_2Suffix3 : ∀ q∈elevenTwoWires186_2Suffix3, orbitChoiceFast elevenTwoShape186 elevenTwoFix186_2 114 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape186 elevenTwoFix186_2 114 q) elevenTwoWires186_2_3 elevenTwoWires186_2Suffix4 elevenTwoOrbitOK186_2_3 elevenTwoOrbitOK186_2Suffix4
private theorem elevenTwoOrbitOK186_2Suffix2 : ∀ q∈elevenTwoWires186_2Suffix2, orbitChoiceFast elevenTwoShape186 elevenTwoFix186_2 114 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape186 elevenTwoFix186_2 114 q) elevenTwoWires186_2_2 elevenTwoWires186_2Suffix3 elevenTwoOrbitOK186_2_2 elevenTwoOrbitOK186_2Suffix3
private theorem elevenTwoOrbitOK186_2Suffix1 : ∀ q∈elevenTwoWires186_2Suffix1, orbitChoiceFast elevenTwoShape186 elevenTwoFix186_2 114 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape186 elevenTwoFix186_2 114 q) elevenTwoWires186_2_1 elevenTwoWires186_2Suffix2 elevenTwoOrbitOK186_2_1 elevenTwoOrbitOK186_2Suffix2
private theorem elevenTwoOrbitOK186_2Suffix0 : ∀ q∈elevenTwoWires186_2Suffix0, orbitChoiceFast elevenTwoShape186 elevenTwoFix186_2 114 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape186 elevenTwoFix186_2 114 q) elevenTwoWires186_2_0 elevenTwoWires186_2Suffix1 elevenTwoOrbitOK186_2_0 elevenTwoOrbitOK186_2Suffix1

theorem elevenTwoOrbitOK186_2 : ∀ q∈elevenTwoWires186_2, orbitChoiceValid elevenTwoShape186 elevenTwoFix186_2 114 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape186 elevenTwoFix186_2 114 q (by decide +kernel) (elevenTwoOrbitOK186_2Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
