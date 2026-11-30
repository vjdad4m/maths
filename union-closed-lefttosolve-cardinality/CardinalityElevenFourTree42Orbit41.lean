import CardinalityElevenFourTree42Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourOrbitOK42_41_0 : ∀ q∈elevenFourWires42_41_0, orbitChoiceFast elevenFourShape42 elevenFourFix42_41 82 q := by decide +kernel
private theorem elevenFourOrbitOK42_41_1 : ∀ q∈elevenFourWires42_41_1, orbitChoiceFast elevenFourShape42 elevenFourFix42_41 82 q := by decide +kernel
private theorem elevenFourOrbitOK42_41Suffix0 : ∀ q∈elevenFourWires42_41Suffix0, orbitChoiceFast elevenFourShape42 elevenFourFix42_41 82 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape42 elevenFourFix42_41 82 q) elevenFourWires42_41_0 elevenFourWires42_41_1 elevenFourOrbitOK42_41_0 elevenFourOrbitOK42_41_1

theorem elevenFourOrbitOK42_41 : ∀ q∈elevenFourWires42_41, orbitChoiceValid elevenFourShape42 elevenFourFix42_41 82 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourShape42 elevenFourFix42_41 82 q (by decide +kernel) (elevenFourOrbitOK42_41Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
