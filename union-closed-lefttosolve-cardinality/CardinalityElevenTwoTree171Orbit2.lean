import CardinalityElevenTwoTree171Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK171_2_0 : ∀ q∈elevenTwoWires171_2_0, orbitChoiceFast elevenTwoShape171 elevenTwoFix171_2 1560 q := by decide +kernel
private theorem elevenTwoOrbitOK171_2_1 : ∀ q∈elevenTwoWires171_2_1, orbitChoiceFast elevenTwoShape171 elevenTwoFix171_2 1560 q := by decide +kernel
private theorem elevenTwoOrbitOK171_2Suffix0 : ∀ q∈elevenTwoWires171_2Suffix0, orbitChoiceFast elevenTwoShape171 elevenTwoFix171_2 1560 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape171 elevenTwoFix171_2 1560 q) elevenTwoWires171_2_0 elevenTwoWires171_2_1 elevenTwoOrbitOK171_2_0 elevenTwoOrbitOK171_2_1

theorem elevenTwoOrbitOK171_2 : ∀ q∈elevenTwoWires171_2, orbitChoiceValid elevenTwoShape171 elevenTwoFix171_2 1560 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape171 elevenTwoFix171_2 1560 q (by decide +kernel) (elevenTwoOrbitOK171_2Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
