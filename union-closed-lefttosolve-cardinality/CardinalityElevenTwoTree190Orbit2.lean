import CardinalityElevenTwoTree190Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK190_2_0 : ∀ q∈elevenTwoWires190_2_0, orbitChoiceFast elevenTwoShape190 elevenTwoFix190_2 98 q := by decide +kernel
private theorem elevenTwoOrbitOK190_2_1 : ∀ q∈elevenTwoWires190_2_1, orbitChoiceFast elevenTwoShape190 elevenTwoFix190_2 98 q := by decide +kernel
private theorem elevenTwoOrbitOK190_2_2 : ∀ q∈elevenTwoWires190_2_2, orbitChoiceFast elevenTwoShape190 elevenTwoFix190_2 98 q := by decide +kernel
private theorem elevenTwoOrbitOK190_2_3 : ∀ q∈elevenTwoWires190_2_3, orbitChoiceFast elevenTwoShape190 elevenTwoFix190_2 98 q := by decide +kernel
private theorem elevenTwoOrbitOK190_2_4 : ∀ q∈elevenTwoWires190_2_4, orbitChoiceFast elevenTwoShape190 elevenTwoFix190_2 98 q := by decide +kernel
private theorem elevenTwoOrbitOK190_2_5 : ∀ q∈elevenTwoWires190_2_5, orbitChoiceFast elevenTwoShape190 elevenTwoFix190_2 98 q := by decide +kernel
private theorem elevenTwoOrbitOK190_2Suffix4 : ∀ q∈elevenTwoWires190_2Suffix4, orbitChoiceFast elevenTwoShape190 elevenTwoFix190_2 98 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape190 elevenTwoFix190_2 98 q) elevenTwoWires190_2_4 elevenTwoWires190_2_5 elevenTwoOrbitOK190_2_4 elevenTwoOrbitOK190_2_5
private theorem elevenTwoOrbitOK190_2Suffix3 : ∀ q∈elevenTwoWires190_2Suffix3, orbitChoiceFast elevenTwoShape190 elevenTwoFix190_2 98 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape190 elevenTwoFix190_2 98 q) elevenTwoWires190_2_3 elevenTwoWires190_2Suffix4 elevenTwoOrbitOK190_2_3 elevenTwoOrbitOK190_2Suffix4
private theorem elevenTwoOrbitOK190_2Suffix2 : ∀ q∈elevenTwoWires190_2Suffix2, orbitChoiceFast elevenTwoShape190 elevenTwoFix190_2 98 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape190 elevenTwoFix190_2 98 q) elevenTwoWires190_2_2 elevenTwoWires190_2Suffix3 elevenTwoOrbitOK190_2_2 elevenTwoOrbitOK190_2Suffix3
private theorem elevenTwoOrbitOK190_2Suffix1 : ∀ q∈elevenTwoWires190_2Suffix1, orbitChoiceFast elevenTwoShape190 elevenTwoFix190_2 98 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape190 elevenTwoFix190_2 98 q) elevenTwoWires190_2_1 elevenTwoWires190_2Suffix2 elevenTwoOrbitOK190_2_1 elevenTwoOrbitOK190_2Suffix2
private theorem elevenTwoOrbitOK190_2Suffix0 : ∀ q∈elevenTwoWires190_2Suffix0, orbitChoiceFast elevenTwoShape190 elevenTwoFix190_2 98 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape190 elevenTwoFix190_2 98 q) elevenTwoWires190_2_0 elevenTwoWires190_2Suffix1 elevenTwoOrbitOK190_2_0 elevenTwoOrbitOK190_2Suffix1

theorem elevenTwoOrbitOK190_2 : ∀ q∈elevenTwoWires190_2, orbitChoiceValid elevenTwoShape190 elevenTwoFix190_2 98 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape190 elevenTwoFix190_2 98 q (by decide +kernel) (elevenTwoOrbitOK190_2Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
