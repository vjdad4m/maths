import CardinalityElevenFourTree41Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourOrbitOK41_2_0 : ∀ q∈elevenFourWires41_2_0, orbitChoiceFast elevenFourShape41 elevenFourFix41_2 51 q := by decide +kernel
private theorem elevenFourOrbitOK41_2_1 : ∀ q∈elevenFourWires41_2_1, orbitChoiceFast elevenFourShape41 elevenFourFix41_2 51 q := by decide +kernel
private theorem elevenFourOrbitOK41_2_2 : ∀ q∈elevenFourWires41_2_2, orbitChoiceFast elevenFourShape41 elevenFourFix41_2 51 q := by decide +kernel
private theorem elevenFourOrbitOK41_2Suffix1 : ∀ q∈elevenFourWires41_2Suffix1, orbitChoiceFast elevenFourShape41 elevenFourFix41_2 51 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape41 elevenFourFix41_2 51 q) elevenFourWires41_2_1 elevenFourWires41_2_2 elevenFourOrbitOK41_2_1 elevenFourOrbitOK41_2_2
private theorem elevenFourOrbitOK41_2Suffix0 : ∀ q∈elevenFourWires41_2Suffix0, orbitChoiceFast elevenFourShape41 elevenFourFix41_2 51 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape41 elevenFourFix41_2 51 q) elevenFourWires41_2_0 elevenFourWires41_2Suffix1 elevenFourOrbitOK41_2_0 elevenFourOrbitOK41_2Suffix1

theorem elevenFourOrbitOK41_2 : ∀ q∈elevenFourWires41_2, orbitChoiceValid elevenFourShape41 elevenFourFix41_2 51 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourShape41 elevenFourFix41_2 51 q (by decide +kernel) (elevenFourOrbitOK41_2Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
