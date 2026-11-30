import CardinalityElevenFourTree62Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourOrbitOK62_7_0 : ∀ q∈elevenFourWires62_7_0, orbitChoiceFast elevenFourShape62 elevenFourFix62_7 152 q := by decide +kernel
private theorem elevenFourOrbitOK62_7_1 : ∀ q∈elevenFourWires62_7_1, orbitChoiceFast elevenFourShape62 elevenFourFix62_7 152 q := by decide +kernel
private theorem elevenFourOrbitOK62_7Suffix0 : ∀ q∈elevenFourWires62_7Suffix0, orbitChoiceFast elevenFourShape62 elevenFourFix62_7 152 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape62 elevenFourFix62_7 152 q) elevenFourWires62_7_0 elevenFourWires62_7_1 elevenFourOrbitOK62_7_0 elevenFourOrbitOK62_7_1

theorem elevenFourOrbitOK62_7 : ∀ q∈elevenFourWires62_7, orbitChoiceValid elevenFourShape62 elevenFourFix62_7 152 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourShape62 elevenFourFix62_7 152 q (by decide +kernel) (elevenFourOrbitOK62_7Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
