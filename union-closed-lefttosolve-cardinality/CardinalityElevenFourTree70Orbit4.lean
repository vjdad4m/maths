import CardinalityElevenFourTree70Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourOrbitOK70_4_0 : ∀ q∈elevenFourWires70_4_0, orbitChoiceFast elevenFourShape70 elevenFourFix70_4 193 q := by decide +kernel
private theorem elevenFourOrbitOK70_4_1 : ∀ q∈elevenFourWires70_4_1, orbitChoiceFast elevenFourShape70 elevenFourFix70_4 193 q := by decide +kernel
private theorem elevenFourOrbitOK70_4Suffix0 : ∀ q∈elevenFourWires70_4Suffix0, orbitChoiceFast elevenFourShape70 elevenFourFix70_4 193 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape70 elevenFourFix70_4 193 q) elevenFourWires70_4_0 elevenFourWires70_4_1 elevenFourOrbitOK70_4_0 elevenFourOrbitOK70_4_1

theorem elevenFourOrbitOK70_4 : ∀ q∈elevenFourWires70_4, orbitChoiceValid elevenFourShape70 elevenFourFix70_4 193 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourShape70 elevenFourFix70_4 193 q (by decide +kernel) (elevenFourOrbitOK70_4Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
