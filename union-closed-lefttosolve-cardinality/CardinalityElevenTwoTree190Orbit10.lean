import CardinalityElevenTwoTree190Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK190_10_0 : ∀ q∈elevenTwoWires190_10_0, orbitChoiceFast elevenTwoShape190 elevenTwoFix190_10 804 q := by decide +kernel
private theorem elevenTwoOrbitOK190_10_1 : ∀ q∈elevenTwoWires190_10_1, orbitChoiceFast elevenTwoShape190 elevenTwoFix190_10 804 q := by decide +kernel
private theorem elevenTwoOrbitOK190_10_2 : ∀ q∈elevenTwoWires190_10_2, orbitChoiceFast elevenTwoShape190 elevenTwoFix190_10 804 q := by decide +kernel
private theorem elevenTwoOrbitOK190_10Suffix1 : ∀ q∈elevenTwoWires190_10Suffix1, orbitChoiceFast elevenTwoShape190 elevenTwoFix190_10 804 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape190 elevenTwoFix190_10 804 q) elevenTwoWires190_10_1 elevenTwoWires190_10_2 elevenTwoOrbitOK190_10_1 elevenTwoOrbitOK190_10_2
private theorem elevenTwoOrbitOK190_10Suffix0 : ∀ q∈elevenTwoWires190_10Suffix0, orbitChoiceFast elevenTwoShape190 elevenTwoFix190_10 804 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape190 elevenTwoFix190_10 804 q) elevenTwoWires190_10_0 elevenTwoWires190_10Suffix1 elevenTwoOrbitOK190_10_0 elevenTwoOrbitOK190_10Suffix1

theorem elevenTwoOrbitOK190_10 : ∀ q∈elevenTwoWires190_10, orbitChoiceValid elevenTwoShape190 elevenTwoFix190_10 804 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape190 elevenTwoFix190_10 804 q (by decide +kernel) (elevenTwoOrbitOK190_10Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
