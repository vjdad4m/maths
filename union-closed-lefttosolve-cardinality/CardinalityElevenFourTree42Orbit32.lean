import CardinalityElevenFourTree42Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourOrbitOK42_32_0 : ∀ q∈elevenFourWires42_32_0, orbitChoiceFast elevenFourShape42 elevenFourFix42_32 1554 q := by decide +kernel

theorem elevenFourOrbitOK42_32 : ∀ q∈elevenFourWires42_32, orbitChoiceValid elevenFourShape42 elevenFourFix42_32 1554 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourShape42 elevenFourFix42_32 1554 q (by decide +kernel) (elevenFourOrbitOK42_32_0 q hq)

end UnionClosedBoundary.FiniteMask
