import CardinalityElevenThreeTree20Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK20_3_0 : ∀ q∈elevenThreeWires20_3_0, orbitChoiceFast elevenThreeShape20 elevenThreeFix20_3 99 q := by decide +kernel
private theorem elevenThreeOrbitOK20_3_1 : ∀ q∈elevenThreeWires20_3_1, orbitChoiceFast elevenThreeShape20 elevenThreeFix20_3 99 q := by decide +kernel
private theorem elevenThreeOrbitOK20_3_2 : ∀ q∈elevenThreeWires20_3_2, orbitChoiceFast elevenThreeShape20 elevenThreeFix20_3 99 q := by decide +kernel
private theorem elevenThreeOrbitOK20_3_3 : ∀ q∈elevenThreeWires20_3_3, orbitChoiceFast elevenThreeShape20 elevenThreeFix20_3 99 q := by decide +kernel
private theorem elevenThreeOrbitOK20_3_4 : ∀ q∈elevenThreeWires20_3_4, orbitChoiceFast elevenThreeShape20 elevenThreeFix20_3 99 q := by decide +kernel
private theorem elevenThreeOrbitOK20_3_5 : ∀ q∈elevenThreeWires20_3_5, orbitChoiceFast elevenThreeShape20 elevenThreeFix20_3 99 q := by decide +kernel
private theorem elevenThreeOrbitOK20_3Suffix4 : ∀ q∈elevenThreeWires20_3Suffix4, orbitChoiceFast elevenThreeShape20 elevenThreeFix20_3 99 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape20 elevenThreeFix20_3 99 q) elevenThreeWires20_3_4 elevenThreeWires20_3_5 elevenThreeOrbitOK20_3_4 elevenThreeOrbitOK20_3_5
private theorem elevenThreeOrbitOK20_3Suffix3 : ∀ q∈elevenThreeWires20_3Suffix3, orbitChoiceFast elevenThreeShape20 elevenThreeFix20_3 99 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape20 elevenThreeFix20_3 99 q) elevenThreeWires20_3_3 elevenThreeWires20_3Suffix4 elevenThreeOrbitOK20_3_3 elevenThreeOrbitOK20_3Suffix4
private theorem elevenThreeOrbitOK20_3Suffix2 : ∀ q∈elevenThreeWires20_3Suffix2, orbitChoiceFast elevenThreeShape20 elevenThreeFix20_3 99 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape20 elevenThreeFix20_3 99 q) elevenThreeWires20_3_2 elevenThreeWires20_3Suffix3 elevenThreeOrbitOK20_3_2 elevenThreeOrbitOK20_3Suffix3
private theorem elevenThreeOrbitOK20_3Suffix1 : ∀ q∈elevenThreeWires20_3Suffix1, orbitChoiceFast elevenThreeShape20 elevenThreeFix20_3 99 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape20 elevenThreeFix20_3 99 q) elevenThreeWires20_3_1 elevenThreeWires20_3Suffix2 elevenThreeOrbitOK20_3_1 elevenThreeOrbitOK20_3Suffix2
private theorem elevenThreeOrbitOK20_3Suffix0 : ∀ q∈elevenThreeWires20_3Suffix0, orbitChoiceFast elevenThreeShape20 elevenThreeFix20_3 99 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape20 elevenThreeFix20_3 99 q) elevenThreeWires20_3_0 elevenThreeWires20_3Suffix1 elevenThreeOrbitOK20_3_0 elevenThreeOrbitOK20_3Suffix1

theorem elevenThreeOrbitOK20_3 : ∀ q∈elevenThreeWires20_3, orbitChoiceValid elevenThreeShape20 elevenThreeFix20_3 99 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape20 elevenThreeFix20_3 99 q (by decide +kernel) (elevenThreeOrbitOK20_3Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
