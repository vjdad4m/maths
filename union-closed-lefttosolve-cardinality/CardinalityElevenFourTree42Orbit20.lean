import CardinalityElevenFourTree42Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourOrbitOK42_20_0 : ∀ q∈elevenFourWires42_20_0, orbitChoiceFast elevenFourShape42 elevenFourFix42_20 213 q := by decide +kernel
private theorem elevenFourOrbitOK42_20_1 : ∀ q∈elevenFourWires42_20_1, orbitChoiceFast elevenFourShape42 elevenFourFix42_20 213 q := by decide +kernel
private theorem elevenFourOrbitOK42_20Suffix0 : ∀ q∈elevenFourWires42_20Suffix0, orbitChoiceFast elevenFourShape42 elevenFourFix42_20 213 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape42 elevenFourFix42_20 213 q) elevenFourWires42_20_0 elevenFourWires42_20_1 elevenFourOrbitOK42_20_0 elevenFourOrbitOK42_20_1

theorem elevenFourOrbitOK42_20 : ∀ q∈elevenFourWires42_20, orbitChoiceValid elevenFourShape42 elevenFourFix42_20 213 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourShape42 elevenFourFix42_20 213 q (by decide +kernel) (elevenFourOrbitOK42_20Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
