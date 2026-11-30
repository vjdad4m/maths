import CardinalityElevenFourTree37Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourOrbitOK37_3_0 : ∀ q∈elevenFourWires37_3_0, orbitChoiceFast elevenFourShape37 elevenFourFix37_3 531 q := by decide +kernel
private theorem elevenFourOrbitOK37_3_1 : ∀ q∈elevenFourWires37_3_1, orbitChoiceFast elevenFourShape37 elevenFourFix37_3 531 q := by decide +kernel
private theorem elevenFourOrbitOK37_3_2 : ∀ q∈elevenFourWires37_3_2, orbitChoiceFast elevenFourShape37 elevenFourFix37_3 531 q := by decide +kernel
private theorem elevenFourOrbitOK37_3Suffix1 : ∀ q∈elevenFourWires37_3Suffix1, orbitChoiceFast elevenFourShape37 elevenFourFix37_3 531 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape37 elevenFourFix37_3 531 q) elevenFourWires37_3_1 elevenFourWires37_3_2 elevenFourOrbitOK37_3_1 elevenFourOrbitOK37_3_2
private theorem elevenFourOrbitOK37_3Suffix0 : ∀ q∈elevenFourWires37_3Suffix0, orbitChoiceFast elevenFourShape37 elevenFourFix37_3 531 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape37 elevenFourFix37_3 531 q) elevenFourWires37_3_0 elevenFourWires37_3Suffix1 elevenFourOrbitOK37_3_0 elevenFourOrbitOK37_3Suffix1

theorem elevenFourOrbitOK37_3 : ∀ q∈elevenFourWires37_3, orbitChoiceValid elevenFourShape37 elevenFourFix37_3 531 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourShape37 elevenFourFix37_3 531 q (by decide +kernel) (elevenFourOrbitOK37_3Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
