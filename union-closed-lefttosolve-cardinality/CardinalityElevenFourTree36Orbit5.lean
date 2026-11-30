import CardinalityElevenFourTree36Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourOrbitOK36_5_0 : ∀ q∈elevenFourWires36_5_0, orbitChoiceFast elevenFourShape36 elevenFourFix36_5 51 q := by decide +kernel
private theorem elevenFourOrbitOK36_5_1 : ∀ q∈elevenFourWires36_5_1, orbitChoiceFast elevenFourShape36 elevenFourFix36_5 51 q := by decide +kernel
private theorem elevenFourOrbitOK36_5Suffix0 : ∀ q∈elevenFourWires36_5Suffix0, orbitChoiceFast elevenFourShape36 elevenFourFix36_5 51 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape36 elevenFourFix36_5 51 q) elevenFourWires36_5_0 elevenFourWires36_5_1 elevenFourOrbitOK36_5_0 elevenFourOrbitOK36_5_1

theorem elevenFourOrbitOK36_5 : ∀ q∈elevenFourWires36_5, orbitChoiceValid elevenFourShape36 elevenFourFix36_5 51 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourShape36 elevenFourFix36_5 51 q (by decide +kernel) (elevenFourOrbitOK36_5Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
