import CardinalityElevenFourTree74Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourOrbitOK74_1_0 : ∀ q∈elevenFourWires74_1_0, orbitChoiceFast elevenFourShape74 elevenFourFix74_1 292 q := by decide +kernel
private theorem elevenFourOrbitOK74_1_1 : ∀ q∈elevenFourWires74_1_1, orbitChoiceFast elevenFourShape74 elevenFourFix74_1 292 q := by decide +kernel
private theorem elevenFourOrbitOK74_1Suffix0 : ∀ q∈elevenFourWires74_1Suffix0, orbitChoiceFast elevenFourShape74 elevenFourFix74_1 292 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape74 elevenFourFix74_1 292 q) elevenFourWires74_1_0 elevenFourWires74_1_1 elevenFourOrbitOK74_1_0 elevenFourOrbitOK74_1_1

theorem elevenFourOrbitOK74_1 : ∀ q∈elevenFourWires74_1, orbitChoiceValid elevenFourShape74 elevenFourFix74_1 292 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourShape74 elevenFourFix74_1 292 q (by decide +kernel) (elevenFourOrbitOK74_1Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
