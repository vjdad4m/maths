import CardinalityElevenThreeTree20Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK20_9_0 : ∀ q∈elevenThreeWires20_9_0, orbitChoiceFast elevenThreeShape20 elevenThreeFix20_9 290 q := by decide +kernel
private theorem elevenThreeOrbitOK20_9_1 : ∀ q∈elevenThreeWires20_9_1, orbitChoiceFast elevenThreeShape20 elevenThreeFix20_9 290 q := by decide +kernel
private theorem elevenThreeOrbitOK20_9_2 : ∀ q∈elevenThreeWires20_9_2, orbitChoiceFast elevenThreeShape20 elevenThreeFix20_9 290 q := by decide +kernel
private theorem elevenThreeOrbitOK20_9Suffix1 : ∀ q∈elevenThreeWires20_9Suffix1, orbitChoiceFast elevenThreeShape20 elevenThreeFix20_9 290 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape20 elevenThreeFix20_9 290 q) elevenThreeWires20_9_1 elevenThreeWires20_9_2 elevenThreeOrbitOK20_9_1 elevenThreeOrbitOK20_9_2
private theorem elevenThreeOrbitOK20_9Suffix0 : ∀ q∈elevenThreeWires20_9Suffix0, orbitChoiceFast elevenThreeShape20 elevenThreeFix20_9 290 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape20 elevenThreeFix20_9 290 q) elevenThreeWires20_9_0 elevenThreeWires20_9Suffix1 elevenThreeOrbitOK20_9_0 elevenThreeOrbitOK20_9Suffix1

theorem elevenThreeOrbitOK20_9 : ∀ q∈elevenThreeWires20_9, orbitChoiceValid elevenThreeShape20 elevenThreeFix20_9 290 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape20 elevenThreeFix20_9 290 q (by decide +kernel) (elevenThreeOrbitOK20_9Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
