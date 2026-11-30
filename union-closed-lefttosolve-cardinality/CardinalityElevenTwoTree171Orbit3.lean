import CardinalityElevenTwoTree171Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK171_3_0 : ∀ q∈elevenTwoWires171_3_0, orbitChoiceFast elevenTwoShape171 elevenTwoFix171_3 1592 q := by decide +kernel
private theorem elevenTwoOrbitOK171_3_1 : ∀ q∈elevenTwoWires171_3_1, orbitChoiceFast elevenTwoShape171 elevenTwoFix171_3 1592 q := by decide +kernel
private theorem elevenTwoOrbitOK171_3_2 : ∀ q∈elevenTwoWires171_3_2, orbitChoiceFast elevenTwoShape171 elevenTwoFix171_3 1592 q := by decide +kernel
private theorem elevenTwoOrbitOK171_3Suffix1 : ∀ q∈elevenTwoWires171_3Suffix1, orbitChoiceFast elevenTwoShape171 elevenTwoFix171_3 1592 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape171 elevenTwoFix171_3 1592 q) elevenTwoWires171_3_1 elevenTwoWires171_3_2 elevenTwoOrbitOK171_3_1 elevenTwoOrbitOK171_3_2
private theorem elevenTwoOrbitOK171_3Suffix0 : ∀ q∈elevenTwoWires171_3Suffix0, orbitChoiceFast elevenTwoShape171 elevenTwoFix171_3 1592 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape171 elevenTwoFix171_3 1592 q) elevenTwoWires171_3_0 elevenTwoWires171_3Suffix1 elevenTwoOrbitOK171_3_0 elevenTwoOrbitOK171_3Suffix1

theorem elevenTwoOrbitOK171_3 : ∀ q∈elevenTwoWires171_3, orbitChoiceValid elevenTwoShape171 elevenTwoFix171_3 1592 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape171 elevenTwoFix171_3 1592 q (by decide +kernel) (elevenTwoOrbitOK171_3Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
