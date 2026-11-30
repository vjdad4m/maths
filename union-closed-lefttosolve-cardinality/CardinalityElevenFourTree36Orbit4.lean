import CardinalityElevenFourTree36Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourOrbitOK36_4_0 : ∀ q∈elevenFourWires36_4_0, orbitChoiceFast elevenFourShape36 elevenFourFix36_4 401 q := by decide +kernel
private theorem elevenFourOrbitOK36_4_1 : ∀ q∈elevenFourWires36_4_1, orbitChoiceFast elevenFourShape36 elevenFourFix36_4 401 q := by decide +kernel
private theorem elevenFourOrbitOK36_4Suffix0 : ∀ q∈elevenFourWires36_4Suffix0, orbitChoiceFast elevenFourShape36 elevenFourFix36_4 401 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape36 elevenFourFix36_4 401 q) elevenFourWires36_4_0 elevenFourWires36_4_1 elevenFourOrbitOK36_4_0 elevenFourOrbitOK36_4_1

theorem elevenFourOrbitOK36_4 : ∀ q∈elevenFourWires36_4, orbitChoiceValid elevenFourShape36 elevenFourFix36_4 401 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourShape36 elevenFourFix36_4 401 q (by decide +kernel) (elevenFourOrbitOK36_4Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
