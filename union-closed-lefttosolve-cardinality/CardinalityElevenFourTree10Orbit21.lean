import CardinalityElevenFourTree10Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourOrbitOK10_21_0 : ∀ q∈elevenFourWires10_21_0, orbitChoiceFast elevenFourShape10 elevenFourFix10_21 776 q := by decide +kernel

theorem elevenFourOrbitOK10_21 : ∀ q∈elevenFourWires10_21, orbitChoiceValid elevenFourShape10 elevenFourFix10_21 776 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourShape10 elevenFourFix10_21 776 q (by decide +kernel) (elevenFourOrbitOK10_21_0 q hq)

end UnionClosedBoundary.FiniteMask
