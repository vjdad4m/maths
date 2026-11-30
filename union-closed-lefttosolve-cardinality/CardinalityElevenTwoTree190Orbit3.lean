import CardinalityElevenTwoTree190Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK190_3_0 : ∀ q∈elevenTwoWires190_3_0, orbitChoiceFast elevenTwoShape190 elevenTwoFix190_3 102 q := by decide +kernel
private theorem elevenTwoOrbitOK190_3_1 : ∀ q∈elevenTwoWires190_3_1, orbitChoiceFast elevenTwoShape190 elevenTwoFix190_3 102 q := by decide +kernel
private theorem elevenTwoOrbitOK190_3_2 : ∀ q∈elevenTwoWires190_3_2, orbitChoiceFast elevenTwoShape190 elevenTwoFix190_3 102 q := by decide +kernel
private theorem elevenTwoOrbitOK190_3_3 : ∀ q∈elevenTwoWires190_3_3, orbitChoiceFast elevenTwoShape190 elevenTwoFix190_3 102 q := by decide +kernel
private theorem elevenTwoOrbitOK190_3_4 : ∀ q∈elevenTwoWires190_3_4, orbitChoiceFast elevenTwoShape190 elevenTwoFix190_3 102 q := by decide +kernel
private theorem elevenTwoOrbitOK190_3_5 : ∀ q∈elevenTwoWires190_3_5, orbitChoiceFast elevenTwoShape190 elevenTwoFix190_3 102 q := by decide +kernel
private theorem elevenTwoOrbitOK190_3Suffix4 : ∀ q∈elevenTwoWires190_3Suffix4, orbitChoiceFast elevenTwoShape190 elevenTwoFix190_3 102 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape190 elevenTwoFix190_3 102 q) elevenTwoWires190_3_4 elevenTwoWires190_3_5 elevenTwoOrbitOK190_3_4 elevenTwoOrbitOK190_3_5
private theorem elevenTwoOrbitOK190_3Suffix3 : ∀ q∈elevenTwoWires190_3Suffix3, orbitChoiceFast elevenTwoShape190 elevenTwoFix190_3 102 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape190 elevenTwoFix190_3 102 q) elevenTwoWires190_3_3 elevenTwoWires190_3Suffix4 elevenTwoOrbitOK190_3_3 elevenTwoOrbitOK190_3Suffix4
private theorem elevenTwoOrbitOK190_3Suffix2 : ∀ q∈elevenTwoWires190_3Suffix2, orbitChoiceFast elevenTwoShape190 elevenTwoFix190_3 102 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape190 elevenTwoFix190_3 102 q) elevenTwoWires190_3_2 elevenTwoWires190_3Suffix3 elevenTwoOrbitOK190_3_2 elevenTwoOrbitOK190_3Suffix3
private theorem elevenTwoOrbitOK190_3Suffix1 : ∀ q∈elevenTwoWires190_3Suffix1, orbitChoiceFast elevenTwoShape190 elevenTwoFix190_3 102 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape190 elevenTwoFix190_3 102 q) elevenTwoWires190_3_1 elevenTwoWires190_3Suffix2 elevenTwoOrbitOK190_3_1 elevenTwoOrbitOK190_3Suffix2
private theorem elevenTwoOrbitOK190_3Suffix0 : ∀ q∈elevenTwoWires190_3Suffix0, orbitChoiceFast elevenTwoShape190 elevenTwoFix190_3 102 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape190 elevenTwoFix190_3 102 q) elevenTwoWires190_3_0 elevenTwoWires190_3Suffix1 elevenTwoOrbitOK190_3_0 elevenTwoOrbitOK190_3Suffix1

theorem elevenTwoOrbitOK190_3 : ∀ q∈elevenTwoWires190_3, orbitChoiceValid elevenTwoShape190 elevenTwoFix190_3 102 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape190 elevenTwoFix190_3 102 q (by decide +kernel) (elevenTwoOrbitOK190_3Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
