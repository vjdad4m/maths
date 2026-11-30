import CardinalityElevenFourTree2Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourOrbitOK2_2_0 : ∀ q∈elevenFourWires2_2_0, orbitChoiceFast elevenFourShape2 elevenFourFix2_2 771 q := by decide +kernel
private theorem elevenFourOrbitOK2_2_1 : ∀ q∈elevenFourWires2_2_1, orbitChoiceFast elevenFourShape2 elevenFourFix2_2 771 q := by decide +kernel
private theorem elevenFourOrbitOK2_2_2 : ∀ q∈elevenFourWires2_2_2, orbitChoiceFast elevenFourShape2 elevenFourFix2_2 771 q := by decide +kernel
private theorem elevenFourOrbitOK2_2Suffix1 : ∀ q∈elevenFourWires2_2Suffix1, orbitChoiceFast elevenFourShape2 elevenFourFix2_2 771 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape2 elevenFourFix2_2 771 q) elevenFourWires2_2_1 elevenFourWires2_2_2 elevenFourOrbitOK2_2_1 elevenFourOrbitOK2_2_2
private theorem elevenFourOrbitOK2_2Suffix0 : ∀ q∈elevenFourWires2_2Suffix0, orbitChoiceFast elevenFourShape2 elevenFourFix2_2 771 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape2 elevenFourFix2_2 771 q) elevenFourWires2_2_0 elevenFourWires2_2Suffix1 elevenFourOrbitOK2_2_0 elevenFourOrbitOK2_2Suffix1

theorem elevenFourOrbitOK2_2 : ∀ q∈elevenFourWires2_2, orbitChoiceValid elevenFourShape2 elevenFourFix2_2 771 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourShape2 elevenFourFix2_2 771 q (by decide +kernel) (elevenFourOrbitOK2_2Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
