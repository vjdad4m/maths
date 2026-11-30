import CardinalityElevenFourTree10Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourOrbitOK10_22_0 : ∀ q∈elevenFourWires10_22_0, orbitChoiceFast elevenFourShape10 elevenFourFix10_22 896 q := by decide +kernel

theorem elevenFourOrbitOK10_22 : ∀ q∈elevenFourWires10_22, orbitChoiceValid elevenFourShape10 elevenFourFix10_22 896 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourShape10 elevenFourFix10_22 896 q (by decide +kernel) (elevenFourOrbitOK10_22_0 q hq)

end UnionClosedBoundary.FiniteMask
