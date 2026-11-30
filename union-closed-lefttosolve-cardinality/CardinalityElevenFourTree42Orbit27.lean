import CardinalityElevenFourTree42Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourOrbitOK42_27_0 : ∀ q∈elevenFourWires42_27_0, orbitChoiceFast elevenFourShape42 elevenFourFix42_27 1680 q := by decide +kernel

theorem elevenFourOrbitOK42_27 : ∀ q∈elevenFourWires42_27, orbitChoiceValid elevenFourShape42 elevenFourFix42_27 1680 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourShape42 elevenFourFix42_27 1680 q (by decide +kernel) (elevenFourOrbitOK42_27_0 q hq)

end UnionClosedBoundary.FiniteMask
