import CardinalityElevenFourTree74Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourOrbitOK74_2_0 : ∀ q∈elevenFourWires74_2_0, orbitChoiceFast elevenFourShape74 elevenFourFix74_2 804 q := by decide +kernel
private theorem elevenFourOrbitOK74_2_1 : ∀ q∈elevenFourWires74_2_1, orbitChoiceFast elevenFourShape74 elevenFourFix74_2 804 q := by decide +kernel
private theorem elevenFourOrbitOK74_2Suffix0 : ∀ q∈elevenFourWires74_2Suffix0, orbitChoiceFast elevenFourShape74 elevenFourFix74_2 804 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape74 elevenFourFix74_2 804 q) elevenFourWires74_2_0 elevenFourWires74_2_1 elevenFourOrbitOK74_2_0 elevenFourOrbitOK74_2_1

theorem elevenFourOrbitOK74_2 : ∀ q∈elevenFourWires74_2, orbitChoiceValid elevenFourShape74 elevenFourFix74_2 804 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourShape74 elevenFourFix74_2 804 q (by decide +kernel) (elevenFourOrbitOK74_2Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
