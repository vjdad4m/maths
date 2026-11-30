import CardinalityElevenFourTree40Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourOrbitOK40_1_0 : ∀ q∈elevenFourWires40_1_0, orbitChoiceFast elevenFourShape40 elevenFourFix40_1 49 q := by decide +kernel
private theorem elevenFourOrbitOK40_1_1 : ∀ q∈elevenFourWires40_1_1, orbitChoiceFast elevenFourShape40 elevenFourFix40_1 49 q := by decide +kernel
private theorem elevenFourOrbitOK40_1_2 : ∀ q∈elevenFourWires40_1_2, orbitChoiceFast elevenFourShape40 elevenFourFix40_1 49 q := by decide +kernel
private theorem elevenFourOrbitOK40_1Suffix1 : ∀ q∈elevenFourWires40_1Suffix1, orbitChoiceFast elevenFourShape40 elevenFourFix40_1 49 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape40 elevenFourFix40_1 49 q) elevenFourWires40_1_1 elevenFourWires40_1_2 elevenFourOrbitOK40_1_1 elevenFourOrbitOK40_1_2
private theorem elevenFourOrbitOK40_1Suffix0 : ∀ q∈elevenFourWires40_1Suffix0, orbitChoiceFast elevenFourShape40 elevenFourFix40_1 49 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape40 elevenFourFix40_1 49 q) elevenFourWires40_1_0 elevenFourWires40_1Suffix1 elevenFourOrbitOK40_1_0 elevenFourOrbitOK40_1Suffix1

theorem elevenFourOrbitOK40_1 : ∀ q∈elevenFourWires40_1, orbitChoiceValid elevenFourShape40 elevenFourFix40_1 49 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourShape40 elevenFourFix40_1 49 q (by decide +kernel) (elevenFourOrbitOK40_1Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
