import CardinalityElevenFourTree70Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourOrbitOK70_2_0 : ∀ q∈elevenFourWires70_2_0, orbitChoiceFast elevenFourShape70 elevenFourFix70_2 208 q := by decide +kernel
private theorem elevenFourOrbitOK70_2_1 : ∀ q∈elevenFourWires70_2_1, orbitChoiceFast elevenFourShape70 elevenFourFix70_2 208 q := by decide +kernel
private theorem elevenFourOrbitOK70_2Suffix0 : ∀ q∈elevenFourWires70_2Suffix0, orbitChoiceFast elevenFourShape70 elevenFourFix70_2 208 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape70 elevenFourFix70_2 208 q) elevenFourWires70_2_0 elevenFourWires70_2_1 elevenFourOrbitOK70_2_0 elevenFourOrbitOK70_2_1

theorem elevenFourOrbitOK70_2 : ∀ q∈elevenFourWires70_2, orbitChoiceValid elevenFourShape70 elevenFourFix70_2 208 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourShape70 elevenFourFix70_2 208 q (by decide +kernel) (elevenFourOrbitOK70_2Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
