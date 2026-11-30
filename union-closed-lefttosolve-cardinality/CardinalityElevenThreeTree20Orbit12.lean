import CardinalityElevenThreeTree20Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK20_12_0 : ∀ q∈elevenThreeWires20_12_0, orbitChoiceFast elevenThreeShape20 elevenThreeFix20_12 354 q := by decide +kernel
private theorem elevenThreeOrbitOK20_12_1 : ∀ q∈elevenThreeWires20_12_1, orbitChoiceFast elevenThreeShape20 elevenThreeFix20_12 354 q := by decide +kernel
private theorem elevenThreeOrbitOK20_12_2 : ∀ q∈elevenThreeWires20_12_2, orbitChoiceFast elevenThreeShape20 elevenThreeFix20_12 354 q := by decide +kernel
private theorem elevenThreeOrbitOK20_12Suffix1 : ∀ q∈elevenThreeWires20_12Suffix1, orbitChoiceFast elevenThreeShape20 elevenThreeFix20_12 354 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape20 elevenThreeFix20_12 354 q) elevenThreeWires20_12_1 elevenThreeWires20_12_2 elevenThreeOrbitOK20_12_1 elevenThreeOrbitOK20_12_2
private theorem elevenThreeOrbitOK20_12Suffix0 : ∀ q∈elevenThreeWires20_12Suffix0, orbitChoiceFast elevenThreeShape20 elevenThreeFix20_12 354 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape20 elevenThreeFix20_12 354 q) elevenThreeWires20_12_0 elevenThreeWires20_12Suffix1 elevenThreeOrbitOK20_12_0 elevenThreeOrbitOK20_12Suffix1

theorem elevenThreeOrbitOK20_12 : ∀ q∈elevenThreeWires20_12, orbitChoiceValid elevenThreeShape20 elevenThreeFix20_12 354 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape20 elevenThreeFix20_12 354 q (by decide +kernel) (elevenThreeOrbitOK20_12Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
