import CardinalityElevenFourTree37Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourOrbitOK37_2_0 : ∀ q∈elevenFourWires37_2_0, orbitChoiceFast elevenFourShape37 elevenFourFix37_2 561 q := by decide +kernel
private theorem elevenFourOrbitOK37_2_1 : ∀ q∈elevenFourWires37_2_1, orbitChoiceFast elevenFourShape37 elevenFourFix37_2 561 q := by decide +kernel
private theorem elevenFourOrbitOK37_2_2 : ∀ q∈elevenFourWires37_2_2, orbitChoiceFast elevenFourShape37 elevenFourFix37_2 561 q := by decide +kernel
private theorem elevenFourOrbitOK37_2Suffix1 : ∀ q∈elevenFourWires37_2Suffix1, orbitChoiceFast elevenFourShape37 elevenFourFix37_2 561 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape37 elevenFourFix37_2 561 q) elevenFourWires37_2_1 elevenFourWires37_2_2 elevenFourOrbitOK37_2_1 elevenFourOrbitOK37_2_2
private theorem elevenFourOrbitOK37_2Suffix0 : ∀ q∈elevenFourWires37_2Suffix0, orbitChoiceFast elevenFourShape37 elevenFourFix37_2 561 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape37 elevenFourFix37_2 561 q) elevenFourWires37_2_0 elevenFourWires37_2Suffix1 elevenFourOrbitOK37_2_0 elevenFourOrbitOK37_2Suffix1

theorem elevenFourOrbitOK37_2 : ∀ q∈elevenFourWires37_2, orbitChoiceValid elevenFourShape37 elevenFourFix37_2 561 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourShape37 elevenFourFix37_2 561 q (by decide +kernel) (elevenFourOrbitOK37_2Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
