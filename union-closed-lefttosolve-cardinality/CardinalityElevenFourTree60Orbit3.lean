import CardinalityElevenFourTree60Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourOrbitOK60_3_0 : ∀ q∈elevenFourWires60_3_0, orbitChoiceFast elevenFourShape60 elevenFourFix60_3 200 q := by decide +kernel

theorem elevenFourOrbitOK60_3 : ∀ q∈elevenFourWires60_3, orbitChoiceValid elevenFourShape60 elevenFourFix60_3 200 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourShape60 elevenFourFix60_3 200 q (by decide +kernel) (elevenFourOrbitOK60_3_0 q hq)

end UnionClosedBoundary.FiniteMask
