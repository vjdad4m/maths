import CardinalityElevenFourTree70Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourOrbitOK70_1_0 : ∀ q∈elevenFourWires70_1_0, orbitChoiceFast elevenFourShape70 elevenFourFix70_1 448 q := by decide +kernel
private theorem elevenFourOrbitOK70_1_1 : ∀ q∈elevenFourWires70_1_1, orbitChoiceFast elevenFourShape70 elevenFourFix70_1 448 q := by decide +kernel
private theorem elevenFourOrbitOK70_1Suffix0 : ∀ q∈elevenFourWires70_1Suffix0, orbitChoiceFast elevenFourShape70 elevenFourFix70_1 448 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape70 elevenFourFix70_1 448 q) elevenFourWires70_1_0 elevenFourWires70_1_1 elevenFourOrbitOK70_1_0 elevenFourOrbitOK70_1_1

theorem elevenFourOrbitOK70_1 : ∀ q∈elevenFourWires70_1, orbitChoiceValid elevenFourShape70 elevenFourFix70_1 448 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourShape70 elevenFourFix70_1 448 q (by decide +kernel) (elevenFourOrbitOK70_1Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
