import CardinalityElevenFourTree60Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourOrbitOK60_4_0 : ∀ q∈elevenFourWires60_4_0, orbitChoiceFast elevenFourShape60 elevenFourFix60_4 193 q := by decide +kernel

theorem elevenFourOrbitOK60_4 : ∀ q∈elevenFourWires60_4, orbitChoiceValid elevenFourShape60 elevenFourFix60_4 193 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourShape60 elevenFourFix60_4 193 q (by decide +kernel) (elevenFourOrbitOK60_4_0 q hq)

end UnionClosedBoundary.FiniteMask
