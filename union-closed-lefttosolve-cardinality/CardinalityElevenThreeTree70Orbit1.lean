import CardinalityElevenThreeTree70Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK70_1_0 : ∀ q∈elevenThreeWires70_1_0, orbitChoiceFast elevenThreeShape70 elevenThreeFix70_1 521 q := by decide +kernel
private theorem elevenThreeOrbitOK70_1_1 : ∀ q∈elevenThreeWires70_1_1, orbitChoiceFast elevenThreeShape70 elevenThreeFix70_1 521 q := by decide +kernel
private theorem elevenThreeOrbitOK70_1Suffix0 : ∀ q∈elevenThreeWires70_1Suffix0, orbitChoiceFast elevenThreeShape70 elevenThreeFix70_1 521 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape70 elevenThreeFix70_1 521 q) elevenThreeWires70_1_0 elevenThreeWires70_1_1 elevenThreeOrbitOK70_1_0 elevenThreeOrbitOK70_1_1

theorem elevenThreeOrbitOK70_1 : ∀ q∈elevenThreeWires70_1, orbitChoiceValid elevenThreeShape70 elevenThreeFix70_1 521 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape70 elevenThreeFix70_1 521 q (by decide +kernel) (elevenThreeOrbitOK70_1Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
