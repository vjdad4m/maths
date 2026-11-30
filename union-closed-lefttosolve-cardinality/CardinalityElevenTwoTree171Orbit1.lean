import CardinalityElevenTwoTree171Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK171_1_0 : ∀ q∈elevenTwoWires171_1_0, orbitChoiceFast elevenTwoShape171 elevenTwoFix171_1 56 q := by decide +kernel
private theorem elevenTwoOrbitOK171_1_1 : ∀ q∈elevenTwoWires171_1_1, orbitChoiceFast elevenTwoShape171 elevenTwoFix171_1 56 q := by decide +kernel
private theorem elevenTwoOrbitOK171_1_2 : ∀ q∈elevenTwoWires171_1_2, orbitChoiceFast elevenTwoShape171 elevenTwoFix171_1 56 q := by decide +kernel
private theorem elevenTwoOrbitOK171_1Suffix1 : ∀ q∈elevenTwoWires171_1Suffix1, orbitChoiceFast elevenTwoShape171 elevenTwoFix171_1 56 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape171 elevenTwoFix171_1 56 q) elevenTwoWires171_1_1 elevenTwoWires171_1_2 elevenTwoOrbitOK171_1_1 elevenTwoOrbitOK171_1_2
private theorem elevenTwoOrbitOK171_1Suffix0 : ∀ q∈elevenTwoWires171_1Suffix0, orbitChoiceFast elevenTwoShape171 elevenTwoFix171_1 56 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape171 elevenTwoFix171_1 56 q) elevenTwoWires171_1_0 elevenTwoWires171_1Suffix1 elevenTwoOrbitOK171_1_0 elevenTwoOrbitOK171_1Suffix1

theorem elevenTwoOrbitOK171_1 : ∀ q∈elevenTwoWires171_1, orbitChoiceValid elevenTwoShape171 elevenTwoFix171_1 56 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape171 elevenTwoFix171_1 56 q (by decide +kernel) (elevenTwoOrbitOK171_1Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
