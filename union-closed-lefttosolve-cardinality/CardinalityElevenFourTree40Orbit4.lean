import CardinalityElevenFourTree40Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourOrbitOK40_4_0 : ∀ q∈elevenFourWires40_4_0, orbitChoiceFast elevenFourShape40 elevenFourFix40_4 19 q := by decide +kernel
private theorem elevenFourOrbitOK40_4_1 : ∀ q∈elevenFourWires40_4_1, orbitChoiceFast elevenFourShape40 elevenFourFix40_4 19 q := by decide +kernel
private theorem elevenFourOrbitOK40_4Suffix0 : ∀ q∈elevenFourWires40_4Suffix0, orbitChoiceFast elevenFourShape40 elevenFourFix40_4 19 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape40 elevenFourFix40_4 19 q) elevenFourWires40_4_0 elevenFourWires40_4_1 elevenFourOrbitOK40_4_0 elevenFourOrbitOK40_4_1

theorem elevenFourOrbitOK40_4 : ∀ q∈elevenFourWires40_4, orbitChoiceValid elevenFourShape40 elevenFourFix40_4 19 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourShape40 elevenFourFix40_4 19 q (by decide +kernel) (elevenFourOrbitOK40_4Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
