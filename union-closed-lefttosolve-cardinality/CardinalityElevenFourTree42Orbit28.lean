import CardinalityElevenFourTree42Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourOrbitOK42_28_0 : ∀ q∈elevenFourWires42_28_0, orbitChoiceFast elevenFourShape42 elevenFourFix42_28 1682 q := by decide +kernel
private theorem elevenFourOrbitOK42_28_1 : ∀ q∈elevenFourWires42_28_1, orbitChoiceFast elevenFourShape42 elevenFourFix42_28 1682 q := by decide +kernel
private theorem elevenFourOrbitOK42_28Suffix0 : ∀ q∈elevenFourWires42_28Suffix0, orbitChoiceFast elevenFourShape42 elevenFourFix42_28 1682 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape42 elevenFourFix42_28 1682 q) elevenFourWires42_28_0 elevenFourWires42_28_1 elevenFourOrbitOK42_28_0 elevenFourOrbitOK42_28_1

theorem elevenFourOrbitOK42_28 : ∀ q∈elevenFourWires42_28, orbitChoiceValid elevenFourShape42 elevenFourFix42_28 1682 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourShape42 elevenFourFix42_28 1682 q (by decide +kernel) (elevenFourOrbitOK42_28Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
