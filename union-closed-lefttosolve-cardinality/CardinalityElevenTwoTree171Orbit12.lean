import CardinalityElevenTwoTree171Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK171_12_0 : ∀ q∈elevenTwoWires171_12_0, orbitChoiceFast elevenTwoShape171 elevenTwoFix171_12 1608 q := by decide +kernel
private theorem elevenTwoOrbitOK171_12_1 : ∀ q∈elevenTwoWires171_12_1, orbitChoiceFast elevenTwoShape171 elevenTwoFix171_12 1608 q := by decide +kernel
private theorem elevenTwoOrbitOK171_12Suffix0 : ∀ q∈elevenTwoWires171_12Suffix0, orbitChoiceFast elevenTwoShape171 elevenTwoFix171_12 1608 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape171 elevenTwoFix171_12 1608 q) elevenTwoWires171_12_0 elevenTwoWires171_12_1 elevenTwoOrbitOK171_12_0 elevenTwoOrbitOK171_12_1

theorem elevenTwoOrbitOK171_12 : ∀ q∈elevenTwoWires171_12, orbitChoiceValid elevenTwoShape171 elevenTwoFix171_12 1608 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape171 elevenTwoFix171_12 1608 q (by decide +kernel) (elevenTwoOrbitOK171_12Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
