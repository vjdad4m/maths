import CardinalityElevenFourTree36Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourOrbitOK36_3_0 : ∀ q∈elevenFourWires36_3_0, orbitChoiceFast elevenFourShape36 elevenFourFix36_3 1553 q := by decide +kernel
private theorem elevenFourOrbitOK36_3_1 : ∀ q∈elevenFourWires36_3_1, orbitChoiceFast elevenFourShape36 elevenFourFix36_3 1553 q := by decide +kernel
private theorem elevenFourOrbitOK36_3Suffix0 : ∀ q∈elevenFourWires36_3Suffix0, orbitChoiceFast elevenFourShape36 elevenFourFix36_3 1553 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape36 elevenFourFix36_3 1553 q) elevenFourWires36_3_0 elevenFourWires36_3_1 elevenFourOrbitOK36_3_0 elevenFourOrbitOK36_3_1

theorem elevenFourOrbitOK36_3 : ∀ q∈elevenFourWires36_3, orbitChoiceValid elevenFourShape36 elevenFourFix36_3 1553 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourShape36 elevenFourFix36_3 1553 q (by decide +kernel) (elevenFourOrbitOK36_3Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
