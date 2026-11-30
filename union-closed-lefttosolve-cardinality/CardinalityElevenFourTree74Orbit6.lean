import CardinalityElevenFourTree74Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourOrbitOK74_6_0 : ∀ q∈elevenFourWires74_6_0, orbitChoiceFast elevenFourShape74 elevenFourFix74_6 289 q := by decide +kernel

theorem elevenFourOrbitOK74_6 : ∀ q∈elevenFourWires74_6, orbitChoiceValid elevenFourShape74 elevenFourFix74_6 289 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourShape74 elevenFourFix74_6 289 q (by decide +kernel) (elevenFourOrbitOK74_6_0 q hq)

end UnionClosedBoundary.FiniteMask
