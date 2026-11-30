import CardinalityElevenFourTree32Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourOrbitOK32_2_0 : ∀ q∈elevenFourWires32_2_0, orbitChoiceFast elevenFourShape32 elevenFourFix32_2 785 q := by decide +kernel
private theorem elevenFourOrbitOK32_2_1 : ∀ q∈elevenFourWires32_2_1, orbitChoiceFast elevenFourShape32 elevenFourFix32_2 785 q := by decide +kernel
private theorem elevenFourOrbitOK32_2_2 : ∀ q∈elevenFourWires32_2_2, orbitChoiceFast elevenFourShape32 elevenFourFix32_2 785 q := by decide +kernel
private theorem elevenFourOrbitOK32_2Suffix1 : ∀ q∈elevenFourWires32_2Suffix1, orbitChoiceFast elevenFourShape32 elevenFourFix32_2 785 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape32 elevenFourFix32_2 785 q) elevenFourWires32_2_1 elevenFourWires32_2_2 elevenFourOrbitOK32_2_1 elevenFourOrbitOK32_2_2
private theorem elevenFourOrbitOK32_2Suffix0 : ∀ q∈elevenFourWires32_2Suffix0, orbitChoiceFast elevenFourShape32 elevenFourFix32_2 785 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape32 elevenFourFix32_2 785 q) elevenFourWires32_2_0 elevenFourWires32_2Suffix1 elevenFourOrbitOK32_2_0 elevenFourOrbitOK32_2Suffix1

theorem elevenFourOrbitOK32_2 : ∀ q∈elevenFourWires32_2, orbitChoiceValid elevenFourShape32 elevenFourFix32_2 785 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourShape32 elevenFourFix32_2 785 q (by decide +kernel) (elevenFourOrbitOK32_2Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
