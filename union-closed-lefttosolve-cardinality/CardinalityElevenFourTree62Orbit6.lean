import CardinalityElevenFourTree62Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourOrbitOK62_6_0 : ∀ q∈elevenFourWires62_6_0, orbitChoiceFast elevenFourShape62 elevenFourFix62_6 385 q := by decide +kernel
private theorem elevenFourOrbitOK62_6_1 : ∀ q∈elevenFourWires62_6_1, orbitChoiceFast elevenFourShape62 elevenFourFix62_6 385 q := by decide +kernel
private theorem elevenFourOrbitOK62_6Suffix0 : ∀ q∈elevenFourWires62_6Suffix0, orbitChoiceFast elevenFourShape62 elevenFourFix62_6 385 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape62 elevenFourFix62_6 385 q) elevenFourWires62_6_0 elevenFourWires62_6_1 elevenFourOrbitOK62_6_0 elevenFourOrbitOK62_6_1

theorem elevenFourOrbitOK62_6 : ∀ q∈elevenFourWires62_6, orbitChoiceValid elevenFourShape62 elevenFourFix62_6 385 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourShape62 elevenFourFix62_6 385 q (by decide +kernel) (elevenFourOrbitOK62_6Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
