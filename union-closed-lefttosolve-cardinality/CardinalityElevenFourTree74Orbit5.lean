import CardinalityElevenFourTree74Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourOrbitOK74_5_0 : ∀ q∈elevenFourWires74_5_0, orbitChoiceFast elevenFourShape74 elevenFourFix74_5 772 q := by decide +kernel

theorem elevenFourOrbitOK74_5 : ∀ q∈elevenFourWires74_5, orbitChoiceValid elevenFourShape74 elevenFourFix74_5 772 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourShape74 elevenFourFix74_5 772 q (by decide +kernel) (elevenFourOrbitOK74_5_0 q hq)

end UnionClosedBoundary.FiniteMask
