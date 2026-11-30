import CardinalityElevenThreeTree70Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK70_4_0 : ∀ q∈elevenThreeWires70_4_0, orbitChoiceFast elevenThreeShape70 elevenThreeFix70_4 25 q := by decide +kernel
private theorem elevenThreeOrbitOK70_4_1 : ∀ q∈elevenThreeWires70_4_1, orbitChoiceFast elevenThreeShape70 elevenThreeFix70_4 25 q := by decide +kernel
private theorem elevenThreeOrbitOK70_4Suffix0 : ∀ q∈elevenThreeWires70_4Suffix0, orbitChoiceFast elevenThreeShape70 elevenThreeFix70_4 25 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape70 elevenThreeFix70_4 25 q) elevenThreeWires70_4_0 elevenThreeWires70_4_1 elevenThreeOrbitOK70_4_0 elevenThreeOrbitOK70_4_1

theorem elevenThreeOrbitOK70_4 : ∀ q∈elevenThreeWires70_4, orbitChoiceValid elevenThreeShape70 elevenThreeFix70_4 25 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape70 elevenThreeFix70_4 25 q (by decide +kernel) (elevenThreeOrbitOK70_4Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
