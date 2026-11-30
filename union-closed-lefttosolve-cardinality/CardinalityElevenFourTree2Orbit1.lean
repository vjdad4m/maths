import CardinalityElevenFourTree2Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourOrbitOK2_1_0 : ∀ q∈elevenFourWires2_1_0, orbitChoiceFast elevenFourShape2 elevenFourFix2_1 259 q := by decide +kernel
private theorem elevenFourOrbitOK2_1_1 : ∀ q∈elevenFourWires2_1_1, orbitChoiceFast elevenFourShape2 elevenFourFix2_1 259 q := by decide +kernel
private theorem elevenFourOrbitOK2_1_2 : ∀ q∈elevenFourWires2_1_2, orbitChoiceFast elevenFourShape2 elevenFourFix2_1 259 q := by decide +kernel
private theorem elevenFourOrbitOK2_1Suffix1 : ∀ q∈elevenFourWires2_1Suffix1, orbitChoiceFast elevenFourShape2 elevenFourFix2_1 259 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape2 elevenFourFix2_1 259 q) elevenFourWires2_1_1 elevenFourWires2_1_2 elevenFourOrbitOK2_1_1 elevenFourOrbitOK2_1_2
private theorem elevenFourOrbitOK2_1Suffix0 : ∀ q∈elevenFourWires2_1Suffix0, orbitChoiceFast elevenFourShape2 elevenFourFix2_1 259 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape2 elevenFourFix2_1 259 q) elevenFourWires2_1_0 elevenFourWires2_1Suffix1 elevenFourOrbitOK2_1_0 elevenFourOrbitOK2_1Suffix1

theorem elevenFourOrbitOK2_1 : ∀ q∈elevenFourWires2_1, orbitChoiceValid elevenFourShape2 elevenFourFix2_1 259 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourShape2 elevenFourFix2_1 259 q (by decide +kernel) (elevenFourOrbitOK2_1Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
