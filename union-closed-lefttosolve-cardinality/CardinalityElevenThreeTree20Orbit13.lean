import CardinalityElevenThreeTree20Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK20_13_0 : ∀ q∈elevenThreeWires20_13_0, orbitChoiceFast elevenThreeShape20 elevenThreeFix20_13 291 q := by decide +kernel
private theorem elevenThreeOrbitOK20_13_1 : ∀ q∈elevenThreeWires20_13_1, orbitChoiceFast elevenThreeShape20 elevenThreeFix20_13 291 q := by decide +kernel
private theorem elevenThreeOrbitOK20_13_2 : ∀ q∈elevenThreeWires20_13_2, orbitChoiceFast elevenThreeShape20 elevenThreeFix20_13 291 q := by decide +kernel
private theorem elevenThreeOrbitOK20_13Suffix1 : ∀ q∈elevenThreeWires20_13Suffix1, orbitChoiceFast elevenThreeShape20 elevenThreeFix20_13 291 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape20 elevenThreeFix20_13 291 q) elevenThreeWires20_13_1 elevenThreeWires20_13_2 elevenThreeOrbitOK20_13_1 elevenThreeOrbitOK20_13_2
private theorem elevenThreeOrbitOK20_13Suffix0 : ∀ q∈elevenThreeWires20_13Suffix0, orbitChoiceFast elevenThreeShape20 elevenThreeFix20_13 291 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape20 elevenThreeFix20_13 291 q) elevenThreeWires20_13_0 elevenThreeWires20_13Suffix1 elevenThreeOrbitOK20_13_0 elevenThreeOrbitOK20_13Suffix1

theorem elevenThreeOrbitOK20_13 : ∀ q∈elevenThreeWires20_13, orbitChoiceValid elevenThreeShape20 elevenThreeFix20_13 291 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape20 elevenThreeFix20_13 291 q (by decide +kernel) (elevenThreeOrbitOK20_13Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
