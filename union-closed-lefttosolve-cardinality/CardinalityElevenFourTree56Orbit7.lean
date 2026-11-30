import CardinalityElevenFourTree56Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourOrbitOK56_7_0 : ∀ q∈elevenFourWires56_7_0, orbitChoiceFast elevenFourShape56 elevenFourFix56_7 105 q := by decide +kernel
private theorem elevenFourOrbitOK56_7_1 : ∀ q∈elevenFourWires56_7_1, orbitChoiceFast elevenFourShape56 elevenFourFix56_7 105 q := by decide +kernel
private theorem elevenFourOrbitOK56_7Suffix0 : ∀ q∈elevenFourWires56_7Suffix0, orbitChoiceFast elevenFourShape56 elevenFourFix56_7 105 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape56 elevenFourFix56_7 105 q) elevenFourWires56_7_0 elevenFourWires56_7_1 elevenFourOrbitOK56_7_0 elevenFourOrbitOK56_7_1

theorem elevenFourOrbitOK56_7 : ∀ q∈elevenFourWires56_7, orbitChoiceValid elevenFourShape56 elevenFourFix56_7 105 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourShape56 elevenFourFix56_7 105 q (by decide +kernel) (elevenFourOrbitOK56_7Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
