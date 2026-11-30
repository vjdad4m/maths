import CardinalityElevenFourTree72Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourOrbitOK72_6_0 : ∀ q∈elevenFourWires72_6_0, orbitChoiceFast elevenFourShape72 elevenFourFix72_6 150 q := by decide +kernel

theorem elevenFourOrbitOK72_6 : ∀ q∈elevenFourWires72_6, orbitChoiceValid elevenFourShape72 elevenFourFix72_6 150 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourShape72 elevenFourFix72_6 150 q (by decide +kernel) (elevenFourOrbitOK72_6_0 q hq)

end UnionClosedBoundary.FiniteMask
