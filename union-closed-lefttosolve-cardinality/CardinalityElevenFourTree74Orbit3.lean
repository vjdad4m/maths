import CardinalityElevenFourTree74Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourOrbitOK74_3_0 : ∀ q∈elevenFourWires74_3_0, orbitChoiceFast elevenFourShape74 elevenFourFix74_3 293 q := by decide +kernel
private theorem elevenFourOrbitOK74_3_1 : ∀ q∈elevenFourWires74_3_1, orbitChoiceFast elevenFourShape74 elevenFourFix74_3 293 q := by decide +kernel
private theorem elevenFourOrbitOK74_3Suffix0 : ∀ q∈elevenFourWires74_3Suffix0, orbitChoiceFast elevenFourShape74 elevenFourFix74_3 293 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape74 elevenFourFix74_3 293 q) elevenFourWires74_3_0 elevenFourWires74_3_1 elevenFourOrbitOK74_3_0 elevenFourOrbitOK74_3_1

theorem elevenFourOrbitOK74_3 : ∀ q∈elevenFourWires74_3, orbitChoiceValid elevenFourShape74 elevenFourFix74_3 293 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourShape74 elevenFourFix74_3 293 q (by decide +kernel) (elevenFourOrbitOK74_3Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
