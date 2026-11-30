import CardinalityElevenThreeTree26Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK26_2_0 : ∀ q∈elevenThreeWires26_2_0, orbitChoiceFast elevenThreeShape26 elevenThreeFix26_2 449 q := by decide +kernel
private theorem elevenThreeOrbitOK26_2_1 : ∀ q∈elevenThreeWires26_2_1, orbitChoiceFast elevenThreeShape26 elevenThreeFix26_2 449 q := by decide +kernel
private theorem elevenThreeOrbitOK26_2_2 : ∀ q∈elevenThreeWires26_2_2, orbitChoiceFast elevenThreeShape26 elevenThreeFix26_2 449 q := by decide +kernel
private theorem elevenThreeOrbitOK26_2_3 : ∀ q∈elevenThreeWires26_2_3, orbitChoiceFast elevenThreeShape26 elevenThreeFix26_2 449 q := by decide +kernel
private theorem elevenThreeOrbitOK26_2Suffix2 : ∀ q∈elevenThreeWires26_2Suffix2, orbitChoiceFast elevenThreeShape26 elevenThreeFix26_2 449 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape26 elevenThreeFix26_2 449 q) elevenThreeWires26_2_2 elevenThreeWires26_2_3 elevenThreeOrbitOK26_2_2 elevenThreeOrbitOK26_2_3
private theorem elevenThreeOrbitOK26_2Suffix1 : ∀ q∈elevenThreeWires26_2Suffix1, orbitChoiceFast elevenThreeShape26 elevenThreeFix26_2 449 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape26 elevenThreeFix26_2 449 q) elevenThreeWires26_2_1 elevenThreeWires26_2Suffix2 elevenThreeOrbitOK26_2_1 elevenThreeOrbitOK26_2Suffix2
private theorem elevenThreeOrbitOK26_2Suffix0 : ∀ q∈elevenThreeWires26_2Suffix0, orbitChoiceFast elevenThreeShape26 elevenThreeFix26_2 449 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape26 elevenThreeFix26_2 449 q) elevenThreeWires26_2_0 elevenThreeWires26_2Suffix1 elevenThreeOrbitOK26_2_0 elevenThreeOrbitOK26_2Suffix1

theorem elevenThreeOrbitOK26_2 : ∀ q∈elevenThreeWires26_2, orbitChoiceValid elevenThreeShape26 elevenThreeFix26_2 449 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape26 elevenThreeFix26_2 449 q (by decide +kernel) (elevenThreeOrbitOK26_2Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
