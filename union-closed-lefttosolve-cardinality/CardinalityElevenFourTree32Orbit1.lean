import CardinalityElevenFourTree32Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourOrbitOK32_1_0 : ∀ q∈elevenFourWires32_1_0, orbitChoiceFast elevenFourShape32 elevenFourFix32_1 273 q := by decide +kernel
private theorem elevenFourOrbitOK32_1_1 : ∀ q∈elevenFourWires32_1_1, orbitChoiceFast elevenFourShape32 elevenFourFix32_1 273 q := by decide +kernel
private theorem elevenFourOrbitOK32_1_2 : ∀ q∈elevenFourWires32_1_2, orbitChoiceFast elevenFourShape32 elevenFourFix32_1 273 q := by decide +kernel
private theorem elevenFourOrbitOK32_1Suffix1 : ∀ q∈elevenFourWires32_1Suffix1, orbitChoiceFast elevenFourShape32 elevenFourFix32_1 273 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape32 elevenFourFix32_1 273 q) elevenFourWires32_1_1 elevenFourWires32_1_2 elevenFourOrbitOK32_1_1 elevenFourOrbitOK32_1_2
private theorem elevenFourOrbitOK32_1Suffix0 : ∀ q∈elevenFourWires32_1Suffix0, orbitChoiceFast elevenFourShape32 elevenFourFix32_1 273 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape32 elevenFourFix32_1 273 q) elevenFourWires32_1_0 elevenFourWires32_1Suffix1 elevenFourOrbitOK32_1_0 elevenFourOrbitOK32_1Suffix1

theorem elevenFourOrbitOK32_1 : ∀ q∈elevenFourWires32_1, orbitChoiceValid elevenFourShape32 elevenFourFix32_1 273 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourShape32 elevenFourFix32_1 273 q (by decide +kernel) (elevenFourOrbitOK32_1Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
