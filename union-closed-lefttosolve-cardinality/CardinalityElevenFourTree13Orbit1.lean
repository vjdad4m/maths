import CardinalityElevenFourTree13Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourOrbitOK13_1_0 : ∀ q∈elevenFourWires13_1_0, orbitChoiceFast elevenFourShape13 elevenFourFix13_1 385 q := by decide +kernel
private theorem elevenFourOrbitOK13_1_1 : ∀ q∈elevenFourWires13_1_1, orbitChoiceFast elevenFourShape13 elevenFourFix13_1 385 q := by decide +kernel
private theorem elevenFourOrbitOK13_1_2 : ∀ q∈elevenFourWires13_1_2, orbitChoiceFast elevenFourShape13 elevenFourFix13_1 385 q := by decide +kernel
private theorem elevenFourOrbitOK13_1Suffix1 : ∀ q∈elevenFourWires13_1Suffix1, orbitChoiceFast elevenFourShape13 elevenFourFix13_1 385 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape13 elevenFourFix13_1 385 q) elevenFourWires13_1_1 elevenFourWires13_1_2 elevenFourOrbitOK13_1_1 elevenFourOrbitOK13_1_2
private theorem elevenFourOrbitOK13_1Suffix0 : ∀ q∈elevenFourWires13_1Suffix0, orbitChoiceFast elevenFourShape13 elevenFourFix13_1 385 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape13 elevenFourFix13_1 385 q) elevenFourWires13_1_0 elevenFourWires13_1Suffix1 elevenFourOrbitOK13_1_0 elevenFourOrbitOK13_1Suffix1

theorem elevenFourOrbitOK13_1 : ∀ q∈elevenFourWires13_1, orbitChoiceValid elevenFourShape13 elevenFourFix13_1 385 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourShape13 elevenFourFix13_1 385 q (by decide +kernel) (elevenFourOrbitOK13_1Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
