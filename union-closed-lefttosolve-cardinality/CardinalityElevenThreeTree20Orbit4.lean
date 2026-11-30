import CardinalityElevenThreeTree20Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK20_4_0 : ∀ q∈elevenThreeWires20_4_0, orbitChoiceFast elevenThreeShape20 elevenThreeFix20_4 224 q := by decide +kernel
private theorem elevenThreeOrbitOK20_4_1 : ∀ q∈elevenThreeWires20_4_1, orbitChoiceFast elevenThreeShape20 elevenThreeFix20_4 224 q := by decide +kernel
private theorem elevenThreeOrbitOK20_4_2 : ∀ q∈elevenThreeWires20_4_2, orbitChoiceFast elevenThreeShape20 elevenThreeFix20_4 224 q := by decide +kernel
private theorem elevenThreeOrbitOK20_4Suffix1 : ∀ q∈elevenThreeWires20_4Suffix1, orbitChoiceFast elevenThreeShape20 elevenThreeFix20_4 224 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape20 elevenThreeFix20_4 224 q) elevenThreeWires20_4_1 elevenThreeWires20_4_2 elevenThreeOrbitOK20_4_1 elevenThreeOrbitOK20_4_2
private theorem elevenThreeOrbitOK20_4Suffix0 : ∀ q∈elevenThreeWires20_4Suffix0, orbitChoiceFast elevenThreeShape20 elevenThreeFix20_4 224 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape20 elevenThreeFix20_4 224 q) elevenThreeWires20_4_0 elevenThreeWires20_4Suffix1 elevenThreeOrbitOK20_4_0 elevenThreeOrbitOK20_4Suffix1

theorem elevenThreeOrbitOK20_4 : ∀ q∈elevenThreeWires20_4, orbitChoiceValid elevenThreeShape20 elevenThreeFix20_4 224 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape20 elevenThreeFix20_4 224 q (by decide +kernel) (elevenThreeOrbitOK20_4Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
