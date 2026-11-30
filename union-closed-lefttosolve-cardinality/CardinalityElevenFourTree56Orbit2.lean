import CardinalityElevenFourTree56Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourOrbitOK56_2_0 : ∀ q∈elevenFourWires56_2_0, orbitChoiceFast elevenFourShape56 elevenFourFix56_2 41 q := by decide +kernel

theorem elevenFourOrbitOK56_2 : ∀ q∈elevenFourWires56_2, orbitChoiceValid elevenFourShape56 elevenFourFix56_2 41 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourShape56 elevenFourFix56_2 41 q (by decide +kernel) (elevenFourOrbitOK56_2_0 q hq)

end UnionClosedBoundary.FiniteMask
