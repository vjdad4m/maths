import CardinalityElevenFourTree41Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourOrbitOK41_1_0 : ∀ q∈elevenFourWires41_1_0, orbitChoiceFast elevenFourShape41 elevenFourFix41_1 49 q := by decide +kernel
private theorem elevenFourOrbitOK41_1_1 : ∀ q∈elevenFourWires41_1_1, orbitChoiceFast elevenFourShape41 elevenFourFix41_1 49 q := by decide +kernel
private theorem elevenFourOrbitOK41_1_2 : ∀ q∈elevenFourWires41_1_2, orbitChoiceFast elevenFourShape41 elevenFourFix41_1 49 q := by decide +kernel
private theorem elevenFourOrbitOK41_1Suffix1 : ∀ q∈elevenFourWires41_1Suffix1, orbitChoiceFast elevenFourShape41 elevenFourFix41_1 49 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape41 elevenFourFix41_1 49 q) elevenFourWires41_1_1 elevenFourWires41_1_2 elevenFourOrbitOK41_1_1 elevenFourOrbitOK41_1_2
private theorem elevenFourOrbitOK41_1Suffix0 : ∀ q∈elevenFourWires41_1Suffix0, orbitChoiceFast elevenFourShape41 elevenFourFix41_1 49 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape41 elevenFourFix41_1 49 q) elevenFourWires41_1_0 elevenFourWires41_1Suffix1 elevenFourOrbitOK41_1_0 elevenFourOrbitOK41_1Suffix1

theorem elevenFourOrbitOK41_1 : ∀ q∈elevenFourWires41_1, orbitChoiceValid elevenFourShape41 elevenFourFix41_1 49 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourShape41 elevenFourFix41_1 49 q (by decide +kernel) (elevenFourOrbitOK41_1Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
