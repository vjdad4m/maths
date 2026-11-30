import CardinalityElevenThreeTree20Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK20_11_0 : ∀ q∈elevenThreeWires20_11_0, orbitChoiceFast elevenThreeShape20 elevenThreeFix20_11 800 q := by decide +kernel
private theorem elevenThreeOrbitOK20_11_1 : ∀ q∈elevenThreeWires20_11_1, orbitChoiceFast elevenThreeShape20 elevenThreeFix20_11 800 q := by decide +kernel
private theorem elevenThreeOrbitOK20_11Suffix0 : ∀ q∈elevenThreeWires20_11Suffix0, orbitChoiceFast elevenThreeShape20 elevenThreeFix20_11 800 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape20 elevenThreeFix20_11 800 q) elevenThreeWires20_11_0 elevenThreeWires20_11_1 elevenThreeOrbitOK20_11_0 elevenThreeOrbitOK20_11_1

theorem elevenThreeOrbitOK20_11 : ∀ q∈elevenThreeWires20_11, orbitChoiceValid elevenThreeShape20 elevenThreeFix20_11 800 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape20 elevenThreeFix20_11 800 q (by decide +kernel) (elevenThreeOrbitOK20_11Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
