import CardinalityElevenFourTree10Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourOrbitOK10_23_0 : ∀ q∈elevenFourWires10_23_0, orbitChoiceFast elevenFourShape10 elevenFourFix10_23 832 q := by decide +kernel

theorem elevenFourOrbitOK10_23 : ∀ q∈elevenFourWires10_23, orbitChoiceValid elevenFourShape10 elevenFourFix10_23 832 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourShape10 elevenFourFix10_23 832 q (by decide +kernel) (elevenFourOrbitOK10_23_0 q hq)

end UnionClosedBoundary.FiniteMask
