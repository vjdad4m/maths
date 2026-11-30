import CardinalityElevenTwoTree171Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK171_11_0 : ∀ q∈elevenTwoWires171_11_0, orbitChoiceFast elevenTwoShape171 elevenTwoFix171_11 200 q := by decide +kernel
private theorem elevenTwoOrbitOK171_11_1 : ∀ q∈elevenTwoWires171_11_1, orbitChoiceFast elevenTwoShape171 elevenTwoFix171_11 200 q := by decide +kernel
private theorem elevenTwoOrbitOK171_11Suffix0 : ∀ q∈elevenTwoWires171_11Suffix0, orbitChoiceFast elevenTwoShape171 elevenTwoFix171_11 200 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape171 elevenTwoFix171_11 200 q) elevenTwoWires171_11_0 elevenTwoWires171_11_1 elevenTwoOrbitOK171_11_0 elevenTwoOrbitOK171_11_1

theorem elevenTwoOrbitOK171_11 : ∀ q∈elevenTwoWires171_11, orbitChoiceValid elevenTwoShape171 elevenTwoFix171_11 200 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape171 elevenTwoFix171_11 200 q (by decide +kernel) (elevenTwoOrbitOK171_11Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
