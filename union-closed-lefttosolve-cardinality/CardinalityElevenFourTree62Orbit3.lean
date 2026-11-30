import CardinalityElevenFourTree62Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourOrbitOK62_3_0 : ∀ q∈elevenFourWires62_3_0, orbitChoiceFast elevenFourShape62 elevenFourFix62_3 153 q := by decide +kernel
private theorem elevenFourOrbitOK62_3_1 : ∀ q∈elevenFourWires62_3_1, orbitChoiceFast elevenFourShape62 elevenFourFix62_3 153 q := by decide +kernel
private theorem elevenFourOrbitOK62_3_2 : ∀ q∈elevenFourWires62_3_2, orbitChoiceFast elevenFourShape62 elevenFourFix62_3 153 q := by decide +kernel
private theorem elevenFourOrbitOK62_3Suffix1 : ∀ q∈elevenFourWires62_3Suffix1, orbitChoiceFast elevenFourShape62 elevenFourFix62_3 153 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape62 elevenFourFix62_3 153 q) elevenFourWires62_3_1 elevenFourWires62_3_2 elevenFourOrbitOK62_3_1 elevenFourOrbitOK62_3_2
private theorem elevenFourOrbitOK62_3Suffix0 : ∀ q∈elevenFourWires62_3Suffix0, orbitChoiceFast elevenFourShape62 elevenFourFix62_3 153 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape62 elevenFourFix62_3 153 q) elevenFourWires62_3_0 elevenFourWires62_3Suffix1 elevenFourOrbitOK62_3_0 elevenFourOrbitOK62_3Suffix1

theorem elevenFourOrbitOK62_3 : ∀ q∈elevenFourWires62_3, orbitChoiceValid elevenFourShape62 elevenFourFix62_3 153 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourShape62 elevenFourFix62_3 153 q (by decide +kernel) (elevenFourOrbitOK62_3Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
