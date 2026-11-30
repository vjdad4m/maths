import CardinalityElevenTwoTree190Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK190_1_0 : ∀ q∈elevenTwoWires190_1_0, orbitChoiceFast elevenTwoShape190 elevenTwoFix190_1 226 q := by decide +kernel
private theorem elevenTwoOrbitOK190_1_1 : ∀ q∈elevenTwoWires190_1_1, orbitChoiceFast elevenTwoShape190 elevenTwoFix190_1 226 q := by decide +kernel
private theorem elevenTwoOrbitOK190_1_2 : ∀ q∈elevenTwoWires190_1_2, orbitChoiceFast elevenTwoShape190 elevenTwoFix190_1 226 q := by decide +kernel
private theorem elevenTwoOrbitOK190_1_3 : ∀ q∈elevenTwoWires190_1_3, orbitChoiceFast elevenTwoShape190 elevenTwoFix190_1 226 q := by decide +kernel
private theorem elevenTwoOrbitOK190_1_4 : ∀ q∈elevenTwoWires190_1_4, orbitChoiceFast elevenTwoShape190 elevenTwoFix190_1 226 q := by decide +kernel
private theorem elevenTwoOrbitOK190_1_5 : ∀ q∈elevenTwoWires190_1_5, orbitChoiceFast elevenTwoShape190 elevenTwoFix190_1 226 q := by decide +kernel
private theorem elevenTwoOrbitOK190_1_6 : ∀ q∈elevenTwoWires190_1_6, orbitChoiceFast elevenTwoShape190 elevenTwoFix190_1 226 q := by decide +kernel
private theorem elevenTwoOrbitOK190_1_7 : ∀ q∈elevenTwoWires190_1_7, orbitChoiceFast elevenTwoShape190 elevenTwoFix190_1 226 q := by decide +kernel
private theorem elevenTwoOrbitOK190_1Suffix6 : ∀ q∈elevenTwoWires190_1Suffix6, orbitChoiceFast elevenTwoShape190 elevenTwoFix190_1 226 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape190 elevenTwoFix190_1 226 q) elevenTwoWires190_1_6 elevenTwoWires190_1_7 elevenTwoOrbitOK190_1_6 elevenTwoOrbitOK190_1_7
private theorem elevenTwoOrbitOK190_1Suffix5 : ∀ q∈elevenTwoWires190_1Suffix5, orbitChoiceFast elevenTwoShape190 elevenTwoFix190_1 226 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape190 elevenTwoFix190_1 226 q) elevenTwoWires190_1_5 elevenTwoWires190_1Suffix6 elevenTwoOrbitOK190_1_5 elevenTwoOrbitOK190_1Suffix6
private theorem elevenTwoOrbitOK190_1Suffix4 : ∀ q∈elevenTwoWires190_1Suffix4, orbitChoiceFast elevenTwoShape190 elevenTwoFix190_1 226 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape190 elevenTwoFix190_1 226 q) elevenTwoWires190_1_4 elevenTwoWires190_1Suffix5 elevenTwoOrbitOK190_1_4 elevenTwoOrbitOK190_1Suffix5
private theorem elevenTwoOrbitOK190_1Suffix3 : ∀ q∈elevenTwoWires190_1Suffix3, orbitChoiceFast elevenTwoShape190 elevenTwoFix190_1 226 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape190 elevenTwoFix190_1 226 q) elevenTwoWires190_1_3 elevenTwoWires190_1Suffix4 elevenTwoOrbitOK190_1_3 elevenTwoOrbitOK190_1Suffix4
private theorem elevenTwoOrbitOK190_1Suffix2 : ∀ q∈elevenTwoWires190_1Suffix2, orbitChoiceFast elevenTwoShape190 elevenTwoFix190_1 226 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape190 elevenTwoFix190_1 226 q) elevenTwoWires190_1_2 elevenTwoWires190_1Suffix3 elevenTwoOrbitOK190_1_2 elevenTwoOrbitOK190_1Suffix3
private theorem elevenTwoOrbitOK190_1Suffix1 : ∀ q∈elevenTwoWires190_1Suffix1, orbitChoiceFast elevenTwoShape190 elevenTwoFix190_1 226 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape190 elevenTwoFix190_1 226 q) elevenTwoWires190_1_1 elevenTwoWires190_1Suffix2 elevenTwoOrbitOK190_1_1 elevenTwoOrbitOK190_1Suffix2
private theorem elevenTwoOrbitOK190_1Suffix0 : ∀ q∈elevenTwoWires190_1Suffix0, orbitChoiceFast elevenTwoShape190 elevenTwoFix190_1 226 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape190 elevenTwoFix190_1 226 q) elevenTwoWires190_1_0 elevenTwoWires190_1Suffix1 elevenTwoOrbitOK190_1_0 elevenTwoOrbitOK190_1Suffix1

theorem elevenTwoOrbitOK190_1 : ∀ q∈elevenTwoWires190_1, orbitChoiceValid elevenTwoShape190 elevenTwoFix190_1 226 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape190 elevenTwoFix190_1 226 q (by decide +kernel) (elevenTwoOrbitOK190_1Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
