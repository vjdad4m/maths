import CardinalityElevenFourTree56Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourOrbitOK56_8_0 : ∀ q∈elevenFourWires56_8_0, orbitChoiceFast elevenFourShape56 elevenFourFix56_8 109 q := by decide +kernel
private theorem elevenFourOrbitOK56_8_1 : ∀ q∈elevenFourWires56_8_1, orbitChoiceFast elevenFourShape56 elevenFourFix56_8 109 q := by decide +kernel
private theorem elevenFourOrbitOK56_8Suffix0 : ∀ q∈elevenFourWires56_8Suffix0, orbitChoiceFast elevenFourShape56 elevenFourFix56_8 109 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape56 elevenFourFix56_8 109 q) elevenFourWires56_8_0 elevenFourWires56_8_1 elevenFourOrbitOK56_8_0 elevenFourOrbitOK56_8_1

theorem elevenFourOrbitOK56_8 : ∀ q∈elevenFourWires56_8, orbitChoiceValid elevenFourShape56 elevenFourFix56_8 109 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourShape56 elevenFourFix56_8 109 q (by decide +kernel) (elevenFourOrbitOK56_8Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
