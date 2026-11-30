import CardinalityElevenThreeTree70Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK70_2_0 : ∀ q∈elevenThreeWires70_2_0, orbitChoiceFast elevenThreeShape70 elevenThreeFix70_2 537 q := by decide +kernel
private theorem elevenThreeOrbitOK70_2_1 : ∀ q∈elevenThreeWires70_2_1, orbitChoiceFast elevenThreeShape70 elevenThreeFix70_2 537 q := by decide +kernel
private theorem elevenThreeOrbitOK70_2_2 : ∀ q∈elevenThreeWires70_2_2, orbitChoiceFast elevenThreeShape70 elevenThreeFix70_2 537 q := by decide +kernel
private theorem elevenThreeOrbitOK70_2Suffix1 : ∀ q∈elevenThreeWires70_2Suffix1, orbitChoiceFast elevenThreeShape70 elevenThreeFix70_2 537 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape70 elevenThreeFix70_2 537 q) elevenThreeWires70_2_1 elevenThreeWires70_2_2 elevenThreeOrbitOK70_2_1 elevenThreeOrbitOK70_2_2
private theorem elevenThreeOrbitOK70_2Suffix0 : ∀ q∈elevenThreeWires70_2Suffix0, orbitChoiceFast elevenThreeShape70 elevenThreeFix70_2 537 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape70 elevenThreeFix70_2 537 q) elevenThreeWires70_2_0 elevenThreeWires70_2Suffix1 elevenThreeOrbitOK70_2_0 elevenThreeOrbitOK70_2Suffix1

theorem elevenThreeOrbitOK70_2 : ∀ q∈elevenThreeWires70_2, orbitChoiceValid elevenThreeShape70 elevenThreeFix70_2 537 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape70 elevenThreeFix70_2 537 q (by decide +kernel) (elevenThreeOrbitOK70_2Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
