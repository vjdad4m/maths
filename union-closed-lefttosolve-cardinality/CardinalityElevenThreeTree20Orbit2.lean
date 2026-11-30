import CardinalityElevenThreeTree20Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK20_2_0 : ∀ q∈elevenThreeWires20_2_0, orbitChoiceFast elevenThreeShape20 elevenThreeFix20_2 97 q := by decide +kernel
private theorem elevenThreeOrbitOK20_2_1 : ∀ q∈elevenThreeWires20_2_1, orbitChoiceFast elevenThreeShape20 elevenThreeFix20_2 97 q := by decide +kernel
private theorem elevenThreeOrbitOK20_2_2 : ∀ q∈elevenThreeWires20_2_2, orbitChoiceFast elevenThreeShape20 elevenThreeFix20_2 97 q := by decide +kernel
private theorem elevenThreeOrbitOK20_2_3 : ∀ q∈elevenThreeWires20_2_3, orbitChoiceFast elevenThreeShape20 elevenThreeFix20_2 97 q := by decide +kernel
private theorem elevenThreeOrbitOK20_2_4 : ∀ q∈elevenThreeWires20_2_4, orbitChoiceFast elevenThreeShape20 elevenThreeFix20_2 97 q := by decide +kernel
private theorem elevenThreeOrbitOK20_2_5 : ∀ q∈elevenThreeWires20_2_5, orbitChoiceFast elevenThreeShape20 elevenThreeFix20_2 97 q := by decide +kernel
private theorem elevenThreeOrbitOK20_2Suffix4 : ∀ q∈elevenThreeWires20_2Suffix4, orbitChoiceFast elevenThreeShape20 elevenThreeFix20_2 97 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape20 elevenThreeFix20_2 97 q) elevenThreeWires20_2_4 elevenThreeWires20_2_5 elevenThreeOrbitOK20_2_4 elevenThreeOrbitOK20_2_5
private theorem elevenThreeOrbitOK20_2Suffix3 : ∀ q∈elevenThreeWires20_2Suffix3, orbitChoiceFast elevenThreeShape20 elevenThreeFix20_2 97 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape20 elevenThreeFix20_2 97 q) elevenThreeWires20_2_3 elevenThreeWires20_2Suffix4 elevenThreeOrbitOK20_2_3 elevenThreeOrbitOK20_2Suffix4
private theorem elevenThreeOrbitOK20_2Suffix2 : ∀ q∈elevenThreeWires20_2Suffix2, orbitChoiceFast elevenThreeShape20 elevenThreeFix20_2 97 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape20 elevenThreeFix20_2 97 q) elevenThreeWires20_2_2 elevenThreeWires20_2Suffix3 elevenThreeOrbitOK20_2_2 elevenThreeOrbitOK20_2Suffix3
private theorem elevenThreeOrbitOK20_2Suffix1 : ∀ q∈elevenThreeWires20_2Suffix1, orbitChoiceFast elevenThreeShape20 elevenThreeFix20_2 97 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape20 elevenThreeFix20_2 97 q) elevenThreeWires20_2_1 elevenThreeWires20_2Suffix2 elevenThreeOrbitOK20_2_1 elevenThreeOrbitOK20_2Suffix2
private theorem elevenThreeOrbitOK20_2Suffix0 : ∀ q∈elevenThreeWires20_2Suffix0, orbitChoiceFast elevenThreeShape20 elevenThreeFix20_2 97 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape20 elevenThreeFix20_2 97 q) elevenThreeWires20_2_0 elevenThreeWires20_2Suffix1 elevenThreeOrbitOK20_2_0 elevenThreeOrbitOK20_2Suffix1

theorem elevenThreeOrbitOK20_2 : ∀ q∈elevenThreeWires20_2, orbitChoiceValid elevenThreeShape20 elevenThreeFix20_2 97 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape20 elevenThreeFix20_2 97 q (by decide +kernel) (elevenThreeOrbitOK20_2Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
