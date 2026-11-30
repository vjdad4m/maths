import CardinalityElevenFourTree42Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourOrbitOK42_5_0 : ∀ q∈elevenFourWires42_5_0, orbitChoiceFast elevenFourShape42 elevenFourFix42_5 19 q := by decide +kernel
private theorem elevenFourOrbitOK42_5_1 : ∀ q∈elevenFourWires42_5_1, orbitChoiceFast elevenFourShape42 elevenFourFix42_5 19 q := by decide +kernel
private theorem elevenFourOrbitOK42_5Suffix0 : ∀ q∈elevenFourWires42_5Suffix0, orbitChoiceFast elevenFourShape42 elevenFourFix42_5 19 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape42 elevenFourFix42_5 19 q) elevenFourWires42_5_0 elevenFourWires42_5_1 elevenFourOrbitOK42_5_0 elevenFourOrbitOK42_5_1

theorem elevenFourOrbitOK42_5 : ∀ q∈elevenFourWires42_5, orbitChoiceValid elevenFourShape42 elevenFourFix42_5 19 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourShape42 elevenFourFix42_5 19 q (by decide +kernel) (elevenFourOrbitOK42_5Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
