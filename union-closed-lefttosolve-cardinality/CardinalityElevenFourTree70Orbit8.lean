import CardinalityElevenFourTree70Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourOrbitOK70_8_0 : ∀ q∈elevenFourWires70_8_0, orbitChoiceFast elevenFourShape70 elevenFourFix70_8 216 q := by decide +kernel
private theorem elevenFourOrbitOK70_8_1 : ∀ q∈elevenFourWires70_8_1, orbitChoiceFast elevenFourShape70 elevenFourFix70_8 216 q := by decide +kernel
private theorem elevenFourOrbitOK70_8Suffix0 : ∀ q∈elevenFourWires70_8Suffix0, orbitChoiceFast elevenFourShape70 elevenFourFix70_8 216 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape70 elevenFourFix70_8 216 q) elevenFourWires70_8_0 elevenFourWires70_8_1 elevenFourOrbitOK70_8_0 elevenFourOrbitOK70_8_1

theorem elevenFourOrbitOK70_8 : ∀ q∈elevenFourWires70_8, orbitChoiceValid elevenFourShape70 elevenFourFix70_8 216 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourShape70 elevenFourFix70_8 216 q (by decide +kernel) (elevenFourOrbitOK70_8Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
