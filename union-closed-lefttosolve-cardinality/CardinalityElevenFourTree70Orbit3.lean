import CardinalityElevenFourTree70Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourOrbitOK70_3_0 : ∀ q∈elevenFourWires70_3_0, orbitChoiceFast elevenFourShape70 elevenFourFix70_3 196 q := by decide +kernel
private theorem elevenFourOrbitOK70_3_1 : ∀ q∈elevenFourWires70_3_1, orbitChoiceFast elevenFourShape70 elevenFourFix70_3 196 q := by decide +kernel
private theorem elevenFourOrbitOK70_3Suffix0 : ∀ q∈elevenFourWires70_3Suffix0, orbitChoiceFast elevenFourShape70 elevenFourFix70_3 196 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape70 elevenFourFix70_3 196 q) elevenFourWires70_3_0 elevenFourWires70_3_1 elevenFourOrbitOK70_3_0 elevenFourOrbitOK70_3_1

theorem elevenFourOrbitOK70_3 : ∀ q∈elevenFourWires70_3, orbitChoiceValid elevenFourShape70 elevenFourFix70_3 196 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourShape70 elevenFourFix70_3 196 q (by decide +kernel) (elevenFourOrbitOK70_3Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
