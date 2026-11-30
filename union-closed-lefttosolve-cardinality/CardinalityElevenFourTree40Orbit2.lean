import CardinalityElevenFourTree40Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourOrbitOK40_2_0 : ∀ q∈elevenFourWires40_2_0, orbitChoiceFast elevenFourShape40 elevenFourFix40_2 51 q := by decide +kernel
private theorem elevenFourOrbitOK40_2_1 : ∀ q∈elevenFourWires40_2_1, orbitChoiceFast elevenFourShape40 elevenFourFix40_2 51 q := by decide +kernel
private theorem elevenFourOrbitOK40_2_2 : ∀ q∈elevenFourWires40_2_2, orbitChoiceFast elevenFourShape40 elevenFourFix40_2 51 q := by decide +kernel
private theorem elevenFourOrbitOK40_2Suffix1 : ∀ q∈elevenFourWires40_2Suffix1, orbitChoiceFast elevenFourShape40 elevenFourFix40_2 51 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape40 elevenFourFix40_2 51 q) elevenFourWires40_2_1 elevenFourWires40_2_2 elevenFourOrbitOK40_2_1 elevenFourOrbitOK40_2_2
private theorem elevenFourOrbitOK40_2Suffix0 : ∀ q∈elevenFourWires40_2Suffix0, orbitChoiceFast elevenFourShape40 elevenFourFix40_2 51 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape40 elevenFourFix40_2 51 q) elevenFourWires40_2_0 elevenFourWires40_2Suffix1 elevenFourOrbitOK40_2_0 elevenFourOrbitOK40_2Suffix1

theorem elevenFourOrbitOK40_2 : ∀ q∈elevenFourWires40_2, orbitChoiceValid elevenFourShape40 elevenFourFix40_2 51 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourShape40 elevenFourFix40_2 51 q (by decide +kernel) (elevenFourOrbitOK40_2Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
