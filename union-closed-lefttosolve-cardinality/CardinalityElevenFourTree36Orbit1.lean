import CardinalityElevenFourTree36Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourOrbitOK36_1_0 : ∀ q∈elevenFourWires36_1_0, orbitChoiceFast elevenFourShape36 elevenFourFix36_1 49 q := by decide +kernel
private theorem elevenFourOrbitOK36_1_1 : ∀ q∈elevenFourWires36_1_1, orbitChoiceFast elevenFourShape36 elevenFourFix36_1 49 q := by decide +kernel
private theorem elevenFourOrbitOK36_1Suffix0 : ∀ q∈elevenFourWires36_1Suffix0, orbitChoiceFast elevenFourShape36 elevenFourFix36_1 49 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape36 elevenFourFix36_1 49 q) elevenFourWires36_1_0 elevenFourWires36_1_1 elevenFourOrbitOK36_1_0 elevenFourOrbitOK36_1_1

theorem elevenFourOrbitOK36_1 : ∀ q∈elevenFourWires36_1, orbitChoiceValid elevenFourShape36 elevenFourFix36_1 49 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourShape36 elevenFourFix36_1 49 q (by decide +kernel) (elevenFourOrbitOK36_1Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
