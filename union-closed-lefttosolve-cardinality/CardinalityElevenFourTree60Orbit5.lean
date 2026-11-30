import CardinalityElevenFourTree60Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourOrbitOK60_5_0 : ∀ q∈elevenFourWires60_5_0, orbitChoiceFast elevenFourShape60 elevenFourFix60_5 1608 q := by decide +kernel

theorem elevenFourOrbitOK60_5 : ∀ q∈elevenFourWires60_5, orbitChoiceValid elevenFourShape60 elevenFourFix60_5 1608 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourShape60 elevenFourFix60_5 1608 q (by decide +kernel) (elevenFourOrbitOK60_5_0 q hq)

end UnionClosedBoundary.FiniteMask
