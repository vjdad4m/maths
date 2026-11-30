import CardinalityElevenFourTree56Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourOrbitOK56_6_0 : ∀ q∈elevenFourWires56_6_0, orbitChoiceFast elevenFourShape56 elevenFourFix56_6 45 q := by decide +kernel

theorem elevenFourOrbitOK56_6 : ∀ q∈elevenFourWires56_6, orbitChoiceValid elevenFourShape56 elevenFourFix56_6 45 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourShape56 elevenFourFix56_6 45 q (by decide +kernel) (elevenFourOrbitOK56_6_0 q hq)

end UnionClosedBoundary.FiniteMask
