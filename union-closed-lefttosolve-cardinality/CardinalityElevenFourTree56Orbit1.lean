import CardinalityElevenFourTree56Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourOrbitOK56_1_0 : ∀ q∈elevenFourWires56_1_0, orbitChoiceFast elevenFourShape56 elevenFourFix56_1 97 q := by decide +kernel
private theorem elevenFourOrbitOK56_1_1 : ∀ q∈elevenFourWires56_1_1, orbitChoiceFast elevenFourShape56 elevenFourFix56_1 97 q := by decide +kernel
private theorem elevenFourOrbitOK56_1Suffix0 : ∀ q∈elevenFourWires56_1Suffix0, orbitChoiceFast elevenFourShape56 elevenFourFix56_1 97 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape56 elevenFourFix56_1 97 q) elevenFourWires56_1_0 elevenFourWires56_1_1 elevenFourOrbitOK56_1_0 elevenFourOrbitOK56_1_1

theorem elevenFourOrbitOK56_1 : ∀ q∈elevenFourWires56_1, orbitChoiceValid elevenFourShape56 elevenFourFix56_1 97 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourShape56 elevenFourFix56_1 97 q (by decide +kernel) (elevenFourOrbitOK56_1Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
