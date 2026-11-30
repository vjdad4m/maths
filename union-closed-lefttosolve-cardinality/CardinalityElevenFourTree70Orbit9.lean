import CardinalityElevenFourTree70Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourOrbitOK70_9_0 : ∀ q∈elevenFourWires70_9_0, orbitChoiceFast elevenFourShape70 elevenFourFix70_9 209 q := by decide +kernel
private theorem elevenFourOrbitOK70_9_1 : ∀ q∈elevenFourWires70_9_1, orbitChoiceFast elevenFourShape70 elevenFourFix70_9 209 q := by decide +kernel
private theorem elevenFourOrbitOK70_9Suffix0 : ∀ q∈elevenFourWires70_9Suffix0, orbitChoiceFast elevenFourShape70 elevenFourFix70_9 209 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape70 elevenFourFix70_9 209 q) elevenFourWires70_9_0 elevenFourWires70_9_1 elevenFourOrbitOK70_9_0 elevenFourOrbitOK70_9_1

theorem elevenFourOrbitOK70_9 : ∀ q∈elevenFourWires70_9, orbitChoiceValid elevenFourShape70 elevenFourFix70_9 209 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourShape70 elevenFourFix70_9 209 q (by decide +kernel) (elevenFourOrbitOK70_9Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
