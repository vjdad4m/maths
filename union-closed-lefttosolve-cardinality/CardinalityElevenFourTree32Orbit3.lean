import CardinalityElevenFourTree32Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourOrbitOK32_3_0 : ∀ q∈elevenFourWires32_3_0, orbitChoiceFast elevenFourShape32 elevenFourFix32_3 275 q := by decide +kernel
private theorem elevenFourOrbitOK32_3_1 : ∀ q∈elevenFourWires32_3_1, orbitChoiceFast elevenFourShape32 elevenFourFix32_3 275 q := by decide +kernel
private theorem elevenFourOrbitOK32_3_2 : ∀ q∈elevenFourWires32_3_2, orbitChoiceFast elevenFourShape32 elevenFourFix32_3 275 q := by decide +kernel
private theorem elevenFourOrbitOK32_3Suffix1 : ∀ q∈elevenFourWires32_3Suffix1, orbitChoiceFast elevenFourShape32 elevenFourFix32_3 275 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape32 elevenFourFix32_3 275 q) elevenFourWires32_3_1 elevenFourWires32_3_2 elevenFourOrbitOK32_3_1 elevenFourOrbitOK32_3_2
private theorem elevenFourOrbitOK32_3Suffix0 : ∀ q∈elevenFourWires32_3Suffix0, orbitChoiceFast elevenFourShape32 elevenFourFix32_3 275 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape32 elevenFourFix32_3 275 q) elevenFourWires32_3_0 elevenFourWires32_3Suffix1 elevenFourOrbitOK32_3_0 elevenFourOrbitOK32_3Suffix1

theorem elevenFourOrbitOK32_3 : ∀ q∈elevenFourWires32_3, orbitChoiceValid elevenFourShape32 elevenFourFix32_3 275 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourShape32 elevenFourFix32_3 275 q (by decide +kernel) (elevenFourOrbitOK32_3Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
