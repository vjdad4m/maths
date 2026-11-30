import CardinalityElevenThreeTree20Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK20_10_0 : ∀ q∈elevenThreeWires20_10_0, orbitChoiceFast elevenThreeShape20 elevenThreeFix20_10 802 q := by decide +kernel
private theorem elevenThreeOrbitOK20_10_1 : ∀ q∈elevenThreeWires20_10_1, orbitChoiceFast elevenThreeShape20 elevenThreeFix20_10 802 q := by decide +kernel
private theorem elevenThreeOrbitOK20_10_2 : ∀ q∈elevenThreeWires20_10_2, orbitChoiceFast elevenThreeShape20 elevenThreeFix20_10 802 q := by decide +kernel
private theorem elevenThreeOrbitOK20_10Suffix1 : ∀ q∈elevenThreeWires20_10Suffix1, orbitChoiceFast elevenThreeShape20 elevenThreeFix20_10 802 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape20 elevenThreeFix20_10 802 q) elevenThreeWires20_10_1 elevenThreeWires20_10_2 elevenThreeOrbitOK20_10_1 elevenThreeOrbitOK20_10_2
private theorem elevenThreeOrbitOK20_10Suffix0 : ∀ q∈elevenThreeWires20_10Suffix0, orbitChoiceFast elevenThreeShape20 elevenThreeFix20_10 802 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape20 elevenThreeFix20_10 802 q) elevenThreeWires20_10_0 elevenThreeWires20_10Suffix1 elevenThreeOrbitOK20_10_0 elevenThreeOrbitOK20_10Suffix1

theorem elevenThreeOrbitOK20_10 : ∀ q∈elevenThreeWires20_10, orbitChoiceValid elevenThreeShape20 elevenThreeFix20_10 802 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape20 elevenThreeFix20_10 802 q (by decide +kernel) (elevenThreeOrbitOK20_10Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
