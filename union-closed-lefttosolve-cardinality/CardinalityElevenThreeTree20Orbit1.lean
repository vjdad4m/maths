import CardinalityElevenThreeTree20Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK20_1_0 : ∀ q∈elevenThreeWires20_1_0, orbitChoiceFast elevenThreeShape20 elevenThreeFix20_1 225 q := by decide +kernel
private theorem elevenThreeOrbitOK20_1_1 : ∀ q∈elevenThreeWires20_1_1, orbitChoiceFast elevenThreeShape20 elevenThreeFix20_1 225 q := by decide +kernel
private theorem elevenThreeOrbitOK20_1_2 : ∀ q∈elevenThreeWires20_1_2, orbitChoiceFast elevenThreeShape20 elevenThreeFix20_1 225 q := by decide +kernel
private theorem elevenThreeOrbitOK20_1_3 : ∀ q∈elevenThreeWires20_1_3, orbitChoiceFast elevenThreeShape20 elevenThreeFix20_1 225 q := by decide +kernel
private theorem elevenThreeOrbitOK20_1_4 : ∀ q∈elevenThreeWires20_1_4, orbitChoiceFast elevenThreeShape20 elevenThreeFix20_1 225 q := by decide +kernel
private theorem elevenThreeOrbitOK20_1_5 : ∀ q∈elevenThreeWires20_1_5, orbitChoiceFast elevenThreeShape20 elevenThreeFix20_1 225 q := by decide +kernel
private theorem elevenThreeOrbitOK20_1_6 : ∀ q∈elevenThreeWires20_1_6, orbitChoiceFast elevenThreeShape20 elevenThreeFix20_1 225 q := by decide +kernel
private theorem elevenThreeOrbitOK20_1_7 : ∀ q∈elevenThreeWires20_1_7, orbitChoiceFast elevenThreeShape20 elevenThreeFix20_1 225 q := by decide +kernel
private theorem elevenThreeOrbitOK20_1Suffix6 : ∀ q∈elevenThreeWires20_1Suffix6, orbitChoiceFast elevenThreeShape20 elevenThreeFix20_1 225 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape20 elevenThreeFix20_1 225 q) elevenThreeWires20_1_6 elevenThreeWires20_1_7 elevenThreeOrbitOK20_1_6 elevenThreeOrbitOK20_1_7
private theorem elevenThreeOrbitOK20_1Suffix5 : ∀ q∈elevenThreeWires20_1Suffix5, orbitChoiceFast elevenThreeShape20 elevenThreeFix20_1 225 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape20 elevenThreeFix20_1 225 q) elevenThreeWires20_1_5 elevenThreeWires20_1Suffix6 elevenThreeOrbitOK20_1_5 elevenThreeOrbitOK20_1Suffix6
private theorem elevenThreeOrbitOK20_1Suffix4 : ∀ q∈elevenThreeWires20_1Suffix4, orbitChoiceFast elevenThreeShape20 elevenThreeFix20_1 225 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape20 elevenThreeFix20_1 225 q) elevenThreeWires20_1_4 elevenThreeWires20_1Suffix5 elevenThreeOrbitOK20_1_4 elevenThreeOrbitOK20_1Suffix5
private theorem elevenThreeOrbitOK20_1Suffix3 : ∀ q∈elevenThreeWires20_1Suffix3, orbitChoiceFast elevenThreeShape20 elevenThreeFix20_1 225 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape20 elevenThreeFix20_1 225 q) elevenThreeWires20_1_3 elevenThreeWires20_1Suffix4 elevenThreeOrbitOK20_1_3 elevenThreeOrbitOK20_1Suffix4
private theorem elevenThreeOrbitOK20_1Suffix2 : ∀ q∈elevenThreeWires20_1Suffix2, orbitChoiceFast elevenThreeShape20 elevenThreeFix20_1 225 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape20 elevenThreeFix20_1 225 q) elevenThreeWires20_1_2 elevenThreeWires20_1Suffix3 elevenThreeOrbitOK20_1_2 elevenThreeOrbitOK20_1Suffix3
private theorem elevenThreeOrbitOK20_1Suffix1 : ∀ q∈elevenThreeWires20_1Suffix1, orbitChoiceFast elevenThreeShape20 elevenThreeFix20_1 225 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape20 elevenThreeFix20_1 225 q) elevenThreeWires20_1_1 elevenThreeWires20_1Suffix2 elevenThreeOrbitOK20_1_1 elevenThreeOrbitOK20_1Suffix2
private theorem elevenThreeOrbitOK20_1Suffix0 : ∀ q∈elevenThreeWires20_1Suffix0, orbitChoiceFast elevenThreeShape20 elevenThreeFix20_1 225 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape20 elevenThreeFix20_1 225 q) elevenThreeWires20_1_0 elevenThreeWires20_1Suffix1 elevenThreeOrbitOK20_1_0 elevenThreeOrbitOK20_1Suffix1

theorem elevenThreeOrbitOK20_1 : ∀ q∈elevenThreeWires20_1, orbitChoiceValid elevenThreeShape20 elevenThreeFix20_1 225 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape20 elevenThreeFix20_1 225 q (by decide +kernel) (elevenThreeOrbitOK20_1Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
