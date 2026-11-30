import CardinalityElevenFourTree61Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourOrbitOK61_18_0 : ∀ q∈elevenFourWires61_18_0, orbitChoiceFast elevenFourShape61 elevenFourFix61_18 322 q := by decide +kernel

theorem elevenFourOrbitOK61_18 : ∀ q∈elevenFourWires61_18, orbitChoiceValid elevenFourShape61 elevenFourFix61_18 322 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourShape61 elevenFourFix61_18 322 q (by decide +kernel) (elevenFourOrbitOK61_18_0 q hq)

end UnionClosedBoundary.FiniteMask
