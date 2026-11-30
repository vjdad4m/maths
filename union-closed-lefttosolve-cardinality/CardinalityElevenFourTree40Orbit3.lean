import CardinalityElevenFourTree40Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourOrbitOK40_3_0 : ∀ q∈elevenFourWires40_3_0, orbitChoiceFast elevenFourShape40 elevenFourFix40_3 1041 q := by decide +kernel
private theorem elevenFourOrbitOK40_3_1 : ∀ q∈elevenFourWires40_3_1, orbitChoiceFast elevenFourShape40 elevenFourFix40_3 1041 q := by decide +kernel
private theorem elevenFourOrbitOK40_3Suffix0 : ∀ q∈elevenFourWires40_3Suffix0, orbitChoiceFast elevenFourShape40 elevenFourFix40_3 1041 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape40 elevenFourFix40_3 1041 q) elevenFourWires40_3_0 elevenFourWires40_3_1 elevenFourOrbitOK40_3_0 elevenFourOrbitOK40_3_1

theorem elevenFourOrbitOK40_3 : ∀ q∈elevenFourWires40_3, orbitChoiceValid elevenFourShape40 elevenFourFix40_3 1041 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourShape40 elevenFourFix40_3 1041 q (by decide +kernel) (elevenFourOrbitOK40_3Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
