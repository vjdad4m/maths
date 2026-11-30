import CardinalityElevenFourTree56Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourOrbitOK56_4_0 : ∀ q∈elevenFourWires56_4_0, orbitChoiceFast elevenFourShape56 elevenFourFix56_4 1633 q := by decide +kernel
private theorem elevenFourOrbitOK56_4_1 : ∀ q∈elevenFourWires56_4_1, orbitChoiceFast elevenFourShape56 elevenFourFix56_4 1633 q := by decide +kernel
private theorem elevenFourOrbitOK56_4Suffix0 : ∀ q∈elevenFourWires56_4Suffix0, orbitChoiceFast elevenFourShape56 elevenFourFix56_4 1633 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape56 elevenFourFix56_4 1633 q) elevenFourWires56_4_0 elevenFourWires56_4_1 elevenFourOrbitOK56_4_0 elevenFourOrbitOK56_4_1

theorem elevenFourOrbitOK56_4 : ∀ q∈elevenFourWires56_4, orbitChoiceValid elevenFourShape56 elevenFourFix56_4 1633 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourShape56 elevenFourFix56_4 1633 q (by decide +kernel) (elevenFourOrbitOK56_4Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
