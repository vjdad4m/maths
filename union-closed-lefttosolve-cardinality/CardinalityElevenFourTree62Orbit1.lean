import CardinalityElevenFourTree62Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourOrbitOK62_1_0 : ∀ q∈elevenFourWires62_1_0, orbitChoiceFast elevenFourShape62 elevenFourFix62_1 393 q := by decide +kernel
private theorem elevenFourOrbitOK62_1_1 : ∀ q∈elevenFourWires62_1_1, orbitChoiceFast elevenFourShape62 elevenFourFix62_1 393 q := by decide +kernel
private theorem elevenFourOrbitOK62_1_2 : ∀ q∈elevenFourWires62_1_2, orbitChoiceFast elevenFourShape62 elevenFourFix62_1 393 q := by decide +kernel
private theorem elevenFourOrbitOK62_1_3 : ∀ q∈elevenFourWires62_1_3, orbitChoiceFast elevenFourShape62 elevenFourFix62_1 393 q := by decide +kernel
private theorem elevenFourOrbitOK62_1_4 : ∀ q∈elevenFourWires62_1_4, orbitChoiceFast elevenFourShape62 elevenFourFix62_1 393 q := by decide +kernel
private theorem elevenFourOrbitOK62_1Suffix3 : ∀ q∈elevenFourWires62_1Suffix3, orbitChoiceFast elevenFourShape62 elevenFourFix62_1 393 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape62 elevenFourFix62_1 393 q) elevenFourWires62_1_3 elevenFourWires62_1_4 elevenFourOrbitOK62_1_3 elevenFourOrbitOK62_1_4
private theorem elevenFourOrbitOK62_1Suffix2 : ∀ q∈elevenFourWires62_1Suffix2, orbitChoiceFast elevenFourShape62 elevenFourFix62_1 393 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape62 elevenFourFix62_1 393 q) elevenFourWires62_1_2 elevenFourWires62_1Suffix3 elevenFourOrbitOK62_1_2 elevenFourOrbitOK62_1Suffix3
private theorem elevenFourOrbitOK62_1Suffix1 : ∀ q∈elevenFourWires62_1Suffix1, orbitChoiceFast elevenFourShape62 elevenFourFix62_1 393 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape62 elevenFourFix62_1 393 q) elevenFourWires62_1_1 elevenFourWires62_1Suffix2 elevenFourOrbitOK62_1_1 elevenFourOrbitOK62_1Suffix2
private theorem elevenFourOrbitOK62_1Suffix0 : ∀ q∈elevenFourWires62_1Suffix0, orbitChoiceFast elevenFourShape62 elevenFourFix62_1 393 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape62 elevenFourFix62_1 393 q) elevenFourWires62_1_0 elevenFourWires62_1Suffix1 elevenFourOrbitOK62_1_0 elevenFourOrbitOK62_1Suffix1

theorem elevenFourOrbitOK62_1 : ∀ q∈elevenFourWires62_1, orbitChoiceValid elevenFourShape62 elevenFourFix62_1 393 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourShape62 elevenFourFix62_1 393 q (by decide +kernel) (elevenFourOrbitOK62_1Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
