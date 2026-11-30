import CardinalityElevenTwoTree171Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK171_5_0 : ∀ q∈elevenTwoWires171_5_0, orbitChoiceFast elevenTwoShape171 elevenTwoFix171_5 120 q := by decide +kernel
private theorem elevenTwoOrbitOK171_5_1 : ∀ q∈elevenTwoWires171_5_1, orbitChoiceFast elevenTwoShape171 elevenTwoFix171_5 120 q := by decide +kernel
private theorem elevenTwoOrbitOK171_5Suffix0 : ∀ q∈elevenTwoWires171_5Suffix0, orbitChoiceFast elevenTwoShape171 elevenTwoFix171_5 120 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape171 elevenTwoFix171_5 120 q) elevenTwoWires171_5_0 elevenTwoWires171_5_1 elevenTwoOrbitOK171_5_0 elevenTwoOrbitOK171_5_1

theorem elevenTwoOrbitOK171_5 : ∀ q∈elevenTwoWires171_5, orbitChoiceValid elevenTwoShape171 elevenTwoFix171_5 120 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape171 elevenTwoFix171_5 120 q (by decide +kernel) (elevenTwoOrbitOK171_5Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
