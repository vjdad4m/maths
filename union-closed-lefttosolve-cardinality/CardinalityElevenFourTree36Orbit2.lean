import CardinalityElevenFourTree36Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourOrbitOK36_2_0 : ∀ q∈elevenFourWires36_2_0, orbitChoiceFast elevenFourShape36 elevenFourFix36_2 19 q := by decide +kernel
private theorem elevenFourOrbitOK36_2_1 : ∀ q∈elevenFourWires36_2_1, orbitChoiceFast elevenFourShape36 elevenFourFix36_2 19 q := by decide +kernel
private theorem elevenFourOrbitOK36_2Suffix0 : ∀ q∈elevenFourWires36_2Suffix0, orbitChoiceFast elevenFourShape36 elevenFourFix36_2 19 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape36 elevenFourFix36_2 19 q) elevenFourWires36_2_0 elevenFourWires36_2_1 elevenFourOrbitOK36_2_0 elevenFourOrbitOK36_2_1

theorem elevenFourOrbitOK36_2 : ∀ q∈elevenFourWires36_2, orbitChoiceValid elevenFourShape36 elevenFourFix36_2 19 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourShape36 elevenFourFix36_2 19 q (by decide +kernel) (elevenFourOrbitOK36_2Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
