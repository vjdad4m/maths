import CardinalityElevenFourTree61Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourOrbitOK61_17_0 : ∀ q∈elevenFourWires61_17_0, orbitChoiceFast elevenFourShape61 elevenFourFix61_17 328 q := by decide +kernel

theorem elevenFourOrbitOK61_17 : ∀ q∈elevenFourWires61_17, orbitChoiceValid elevenFourShape61 elevenFourFix61_17 328 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourShape61 elevenFourFix61_17 328 q (by decide +kernel) (elevenFourOrbitOK61_17_0 q hq)

end UnionClosedBoundary.FiniteMask
