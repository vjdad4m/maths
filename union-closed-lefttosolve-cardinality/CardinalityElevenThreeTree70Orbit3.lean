import CardinalityElevenThreeTree70Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK70_3_0 : ∀ q∈elevenThreeWires70_3_0, orbitChoiceFast elevenThreeShape70 elevenThreeFix70_3 536 q := by decide +kernel
private theorem elevenThreeOrbitOK70_3_1 : ∀ q∈elevenThreeWires70_3_1, orbitChoiceFast elevenThreeShape70 elevenThreeFix70_3 536 q := by decide +kernel
private theorem elevenThreeOrbitOK70_3Suffix0 : ∀ q∈elevenThreeWires70_3Suffix0, orbitChoiceFast elevenThreeShape70 elevenThreeFix70_3 536 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape70 elevenThreeFix70_3 536 q) elevenThreeWires70_3_0 elevenThreeWires70_3_1 elevenThreeOrbitOK70_3_0 elevenThreeOrbitOK70_3_1

theorem elevenThreeOrbitOK70_3 : ∀ q∈elevenThreeWires70_3, orbitChoiceValid elevenThreeShape70 elevenThreeFix70_3 536 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape70 elevenThreeFix70_3 536 q (by decide +kernel) (elevenThreeOrbitOK70_3Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
