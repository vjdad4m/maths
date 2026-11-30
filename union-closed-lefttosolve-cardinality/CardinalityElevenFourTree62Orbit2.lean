import CardinalityElevenFourTree62Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourOrbitOK62_2_0 : ∀ q∈elevenFourWires62_2_0, orbitChoiceFast elevenFourShape62 elevenFourFix62_2 137 q := by decide +kernel
private theorem elevenFourOrbitOK62_2_1 : ∀ q∈elevenFourWires62_2_1, orbitChoiceFast elevenFourShape62 elevenFourFix62_2 137 q := by decide +kernel
private theorem elevenFourOrbitOK62_2_2 : ∀ q∈elevenFourWires62_2_2, orbitChoiceFast elevenFourShape62 elevenFourFix62_2 137 q := by decide +kernel
private theorem elevenFourOrbitOK62_2Suffix1 : ∀ q∈elevenFourWires62_2Suffix1, orbitChoiceFast elevenFourShape62 elevenFourFix62_2 137 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape62 elevenFourFix62_2 137 q) elevenFourWires62_2_1 elevenFourWires62_2_2 elevenFourOrbitOK62_2_1 elevenFourOrbitOK62_2_2
private theorem elevenFourOrbitOK62_2Suffix0 : ∀ q∈elevenFourWires62_2Suffix0, orbitChoiceFast elevenFourShape62 elevenFourFix62_2 137 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape62 elevenFourFix62_2 137 q) elevenFourWires62_2_0 elevenFourWires62_2Suffix1 elevenFourOrbitOK62_2_0 elevenFourOrbitOK62_2Suffix1

theorem elevenFourOrbitOK62_2 : ∀ q∈elevenFourWires62_2, orbitChoiceValid elevenFourShape62 elevenFourFix62_2 137 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourShape62 elevenFourFix62_2 137 q (by decide +kernel) (elevenFourOrbitOK62_2Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
