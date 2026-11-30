import CardinalityElevenFourTree42Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourOrbitOK42_10_0 : ∀ q∈elevenFourWires42_10_0, orbitChoiceFast elevenFourShape42 elevenFourFix42_10 181 q := by decide +kernel
private theorem elevenFourOrbitOK42_10_1 : ∀ q∈elevenFourWires42_10_1, orbitChoiceFast elevenFourShape42 elevenFourFix42_10 181 q := by decide +kernel
private theorem elevenFourOrbitOK42_10Suffix0 : ∀ q∈elevenFourWires42_10Suffix0, orbitChoiceFast elevenFourShape42 elevenFourFix42_10 181 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape42 elevenFourFix42_10 181 q) elevenFourWires42_10_0 elevenFourWires42_10_1 elevenFourOrbitOK42_10_0 elevenFourOrbitOK42_10_1

theorem elevenFourOrbitOK42_10 : ∀ q∈elevenFourWires42_10, orbitChoiceValid elevenFourShape42 elevenFourFix42_10 181 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourShape42 elevenFourFix42_10 181 q (by decide +kernel) (elevenFourOrbitOK42_10Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
