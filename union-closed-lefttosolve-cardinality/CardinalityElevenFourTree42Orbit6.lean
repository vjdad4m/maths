import CardinalityElevenFourTree42Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourOrbitOK42_6_0 : ∀ q∈elevenFourWires42_6_0, orbitChoiceFast elevenFourShape42 elevenFourFix42_6 1553 q := by decide +kernel
private theorem elevenFourOrbitOK42_6_1 : ∀ q∈elevenFourWires42_6_1, orbitChoiceFast elevenFourShape42 elevenFourFix42_6 1553 q := by decide +kernel
private theorem elevenFourOrbitOK42_6Suffix0 : ∀ q∈elevenFourWires42_6Suffix0, orbitChoiceFast elevenFourShape42 elevenFourFix42_6 1553 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape42 elevenFourFix42_6 1553 q) elevenFourWires42_6_0 elevenFourWires42_6_1 elevenFourOrbitOK42_6_0 elevenFourOrbitOK42_6_1

theorem elevenFourOrbitOK42_6 : ∀ q∈elevenFourWires42_6, orbitChoiceValid elevenFourShape42 elevenFourFix42_6 1553 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourShape42 elevenFourFix42_6 1553 q (by decide +kernel) (elevenFourOrbitOK42_6Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
