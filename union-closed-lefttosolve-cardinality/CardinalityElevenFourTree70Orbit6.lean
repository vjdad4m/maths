import CardinalityElevenFourTree70Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourOrbitOK70_6_0 : ∀ q∈elevenFourWires70_6_0, orbitChoiceFast elevenFourShape70 elevenFourFix70_6 464 q := by decide +kernel
private theorem elevenFourOrbitOK70_6_1 : ∀ q∈elevenFourWires70_6_1, orbitChoiceFast elevenFourShape70 elevenFourFix70_6 464 q := by decide +kernel
private theorem elevenFourOrbitOK70_6Suffix0 : ∀ q∈elevenFourWires70_6Suffix0, orbitChoiceFast elevenFourShape70 elevenFourFix70_6 464 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape70 elevenFourFix70_6 464 q) elevenFourWires70_6_0 elevenFourWires70_6_1 elevenFourOrbitOK70_6_0 elevenFourOrbitOK70_6_1

theorem elevenFourOrbitOK70_6 : ∀ q∈elevenFourWires70_6, orbitChoiceValid elevenFourShape70 elevenFourFix70_6 464 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourShape70 elevenFourFix70_6 464 q (by decide +kernel) (elevenFourOrbitOK70_6Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
