import CardinalityElevenThreeTree26Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK26_1_0 : ∀ q∈elevenThreeWires26_1_0, orbitChoiceFast elevenThreeShape26 elevenThreeFix26_1 193 q := by decide +kernel
private theorem elevenThreeOrbitOK26_1_1 : ∀ q∈elevenThreeWires26_1_1, orbitChoiceFast elevenThreeShape26 elevenThreeFix26_1 193 q := by decide +kernel
private theorem elevenThreeOrbitOK26_1_2 : ∀ q∈elevenThreeWires26_1_2, orbitChoiceFast elevenThreeShape26 elevenThreeFix26_1 193 q := by decide +kernel
private theorem elevenThreeOrbitOK26_1_3 : ∀ q∈elevenThreeWires26_1_3, orbitChoiceFast elevenThreeShape26 elevenThreeFix26_1 193 q := by decide +kernel
private theorem elevenThreeOrbitOK26_1Suffix2 : ∀ q∈elevenThreeWires26_1Suffix2, orbitChoiceFast elevenThreeShape26 elevenThreeFix26_1 193 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape26 elevenThreeFix26_1 193 q) elevenThreeWires26_1_2 elevenThreeWires26_1_3 elevenThreeOrbitOK26_1_2 elevenThreeOrbitOK26_1_3
private theorem elevenThreeOrbitOK26_1Suffix1 : ∀ q∈elevenThreeWires26_1Suffix1, orbitChoiceFast elevenThreeShape26 elevenThreeFix26_1 193 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape26 elevenThreeFix26_1 193 q) elevenThreeWires26_1_1 elevenThreeWires26_1Suffix2 elevenThreeOrbitOK26_1_1 elevenThreeOrbitOK26_1Suffix2
private theorem elevenThreeOrbitOK26_1Suffix0 : ∀ q∈elevenThreeWires26_1Suffix0, orbitChoiceFast elevenThreeShape26 elevenThreeFix26_1 193 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape26 elevenThreeFix26_1 193 q) elevenThreeWires26_1_0 elevenThreeWires26_1Suffix1 elevenThreeOrbitOK26_1_0 elevenThreeOrbitOK26_1Suffix1

theorem elevenThreeOrbitOK26_1 : ∀ q∈elevenThreeWires26_1, orbitChoiceValid elevenThreeShape26 elevenThreeFix26_1 193 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape26 elevenThreeFix26_1 193 q (by decide +kernel) (elevenThreeOrbitOK26_1Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
