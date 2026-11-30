import CardinalityElevenFourTree61Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourOrbitOK61_15_0 : ∀ q∈elevenFourWires61_15_0, orbitChoiceFast elevenFourShape61 elevenFourFix61_15 832 q := by decide +kernel

theorem elevenFourOrbitOK61_15 : ∀ q∈elevenFourWires61_15, orbitChoiceValid elevenFourShape61 elevenFourFix61_15 832 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourShape61 elevenFourFix61_15 832 q (by decide +kernel) (elevenFourOrbitOK61_15_0 q hq)

end UnionClosedBoundary.FiniteMask
