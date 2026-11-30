import CardinalityElevenFourTree62Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourOrbitOK62_5_0 : ∀ q∈elevenFourWires62_5_0, orbitChoiceFast elevenFourShape62 elevenFourFix62_5 408 q := by decide +kernel
private theorem elevenFourOrbitOK62_5_1 : ∀ q∈elevenFourWires62_5_1, orbitChoiceFast elevenFourShape62 elevenFourFix62_5 408 q := by decide +kernel
private theorem elevenFourOrbitOK62_5_2 : ∀ q∈elevenFourWires62_5_2, orbitChoiceFast elevenFourShape62 elevenFourFix62_5 408 q := by decide +kernel
private theorem elevenFourOrbitOK62_5Suffix1 : ∀ q∈elevenFourWires62_5Suffix1, orbitChoiceFast elevenFourShape62 elevenFourFix62_5 408 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape62 elevenFourFix62_5 408 q) elevenFourWires62_5_1 elevenFourWires62_5_2 elevenFourOrbitOK62_5_1 elevenFourOrbitOK62_5_2
private theorem elevenFourOrbitOK62_5Suffix0 : ∀ q∈elevenFourWires62_5Suffix0, orbitChoiceFast elevenFourShape62 elevenFourFix62_5 408 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape62 elevenFourFix62_5 408 q) elevenFourWires62_5_0 elevenFourWires62_5Suffix1 elevenFourOrbitOK62_5_0 elevenFourOrbitOK62_5Suffix1

theorem elevenFourOrbitOK62_5 : ∀ q∈elevenFourWires62_5, orbitChoiceValid elevenFourShape62 elevenFourFix62_5 408 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourShape62 elevenFourFix62_5 408 q (by decide +kernel) (elevenFourOrbitOK62_5Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
