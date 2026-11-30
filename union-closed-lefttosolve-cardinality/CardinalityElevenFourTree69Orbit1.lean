import CardinalityElevenFourTree69Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourOrbitOK69_1_0 : ∀ q∈elevenFourWires69_1_0, orbitChoiceFast elevenFourShape69 elevenFourFix69_1 1600 q := by decide +kernel

theorem elevenFourOrbitOK69_1 : ∀ q∈elevenFourWires69_1, orbitChoiceValid elevenFourShape69 elevenFourFix69_1 1600 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourShape69 elevenFourFix69_1 1600 q (by decide +kernel) (elevenFourOrbitOK69_1_0 q hq)

end UnionClosedBoundary.FiniteMask
