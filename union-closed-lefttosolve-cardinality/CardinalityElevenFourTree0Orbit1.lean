import CardinalityElevenFourTree0Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourOrbitOK0_1_0 : ∀ q∈elevenFourWires0_1_0, orbitChoiceFast elevenFourShape0 elevenFourFix0_1 1027 q := by decide +kernel

theorem elevenFourOrbitOK0_1 : ∀ q∈elevenFourWires0_1, orbitChoiceValid elevenFourShape0 elevenFourFix0_1 1027 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourShape0 elevenFourFix0_1 1027 q (by decide +kernel) (elevenFourOrbitOK0_1_0 q hq)

end UnionClosedBoundary.FiniteMask
