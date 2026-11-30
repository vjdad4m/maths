import CardinalityElevenFourTree61Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourOrbitOK61_19_0 : ∀ q∈elevenFourWires61_19_0, orbitChoiceFast elevenFourShape61 elevenFourFix61_19 848 q := by decide +kernel

theorem elevenFourOrbitOK61_19 : ∀ q∈elevenFourWires61_19, orbitChoiceValid elevenFourShape61 elevenFourFix61_19 848 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourShape61 elevenFourFix61_19 848 q (by decide +kernel) (elevenFourOrbitOK61_19_0 q hq)

end UnionClosedBoundary.FiniteMask
