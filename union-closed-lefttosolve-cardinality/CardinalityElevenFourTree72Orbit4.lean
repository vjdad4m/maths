import CardinalityElevenFourTree72Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourOrbitOK72_4_0 : ∀ q∈elevenFourWires72_4_0, orbitChoiceFast elevenFourShape72 elevenFourFix72_4 145 q := by decide +kernel

theorem elevenFourOrbitOK72_4 : ∀ q∈elevenFourWires72_4, orbitChoiceValid elevenFourShape72 elevenFourFix72_4 145 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourShape72 elevenFourFix72_4 145 q (by decide +kernel) (elevenFourOrbitOK72_4_0 q hq)

end UnionClosedBoundary.FiniteMask
