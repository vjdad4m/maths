import CardinalityElevenTwoTree190Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK190_4_0 : ∀ q∈elevenTwoWires190_4_0, orbitChoiceFast elevenTwoShape190 elevenTwoFix190_4 224 q := by decide +kernel
private theorem elevenTwoOrbitOK190_4_1 : ∀ q∈elevenTwoWires190_4_1, orbitChoiceFast elevenTwoShape190 elevenTwoFix190_4 224 q := by decide +kernel
private theorem elevenTwoOrbitOK190_4_2 : ∀ q∈elevenTwoWires190_4_2, orbitChoiceFast elevenTwoShape190 elevenTwoFix190_4 224 q := by decide +kernel
private theorem elevenTwoOrbitOK190_4Suffix1 : ∀ q∈elevenTwoWires190_4Suffix1, orbitChoiceFast elevenTwoShape190 elevenTwoFix190_4 224 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape190 elevenTwoFix190_4 224 q) elevenTwoWires190_4_1 elevenTwoWires190_4_2 elevenTwoOrbitOK190_4_1 elevenTwoOrbitOK190_4_2
private theorem elevenTwoOrbitOK190_4Suffix0 : ∀ q∈elevenTwoWires190_4Suffix0, orbitChoiceFast elevenTwoShape190 elevenTwoFix190_4 224 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape190 elevenTwoFix190_4 224 q) elevenTwoWires190_4_0 elevenTwoWires190_4Suffix1 elevenTwoOrbitOK190_4_0 elevenTwoOrbitOK190_4Suffix1

theorem elevenTwoOrbitOK190_4 : ∀ q∈elevenTwoWires190_4, orbitChoiceValid elevenTwoShape190 elevenTwoFix190_4 224 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape190 elevenTwoFix190_4 224 q (by decide +kernel) (elevenTwoOrbitOK190_4Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
