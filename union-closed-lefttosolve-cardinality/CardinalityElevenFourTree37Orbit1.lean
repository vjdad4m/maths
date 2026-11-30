import CardinalityElevenFourTree37Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourOrbitOK37_1_0 : ∀ q∈elevenFourWires37_1_0, orbitChoiceFast elevenFourShape37 elevenFourFix37_1 529 q := by decide +kernel
private theorem elevenFourOrbitOK37_1_1 : ∀ q∈elevenFourWires37_1_1, orbitChoiceFast elevenFourShape37 elevenFourFix37_1 529 q := by decide +kernel
private theorem elevenFourOrbitOK37_1_2 : ∀ q∈elevenFourWires37_1_2, orbitChoiceFast elevenFourShape37 elevenFourFix37_1 529 q := by decide +kernel
private theorem elevenFourOrbitOK37_1Suffix1 : ∀ q∈elevenFourWires37_1Suffix1, orbitChoiceFast elevenFourShape37 elevenFourFix37_1 529 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape37 elevenFourFix37_1 529 q) elevenFourWires37_1_1 elevenFourWires37_1_2 elevenFourOrbitOK37_1_1 elevenFourOrbitOK37_1_2
private theorem elevenFourOrbitOK37_1Suffix0 : ∀ q∈elevenFourWires37_1Suffix0, orbitChoiceFast elevenFourShape37 elevenFourFix37_1 529 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape37 elevenFourFix37_1 529 q) elevenFourWires37_1_0 elevenFourWires37_1Suffix1 elevenFourOrbitOK37_1_0 elevenFourOrbitOK37_1Suffix1

theorem elevenFourOrbitOK37_1 : ∀ q∈elevenFourWires37_1, orbitChoiceValid elevenFourShape37 elevenFourFix37_1 529 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourShape37 elevenFourFix37_1 529 q (by decide +kernel) (elevenFourOrbitOK37_1Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
