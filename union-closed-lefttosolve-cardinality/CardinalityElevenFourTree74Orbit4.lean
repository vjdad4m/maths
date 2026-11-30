import CardinalityElevenFourTree74Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourOrbitOK74_4_0 : ∀ q∈elevenFourWires74_4_0, orbitChoiceFast elevenFourShape74 elevenFourFix74_4 800 q := by decide +kernel

theorem elevenFourOrbitOK74_4 : ∀ q∈elevenFourWires74_4, orbitChoiceValid elevenFourShape74 elevenFourFix74_4 800 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourShape74 elevenFourFix74_4 800 q (by decide +kernel) (elevenFourOrbitOK74_4_0 q hq)

end UnionClosedBoundary.FiniteMask
