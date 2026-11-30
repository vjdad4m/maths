import CardinalityElevenThreeTree134Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK134_1_0 : ∀ q∈elevenThreeWires134_1_0, orbitChoiceFast elevenThreeShape134 elevenThreeFix134_1 146 q := by decide +kernel
private theorem elevenThreeOrbitOK134_1_1 : ∀ q∈elevenThreeWires134_1_1, orbitChoiceFast elevenThreeShape134 elevenThreeFix134_1 146 q := by decide +kernel
private theorem elevenThreeOrbitOK134_1Suffix0 : ∀ q∈elevenThreeWires134_1Suffix0, orbitChoiceFast elevenThreeShape134 elevenThreeFix134_1 146 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape134 elevenThreeFix134_1 146 q) elevenThreeWires134_1_0 elevenThreeWires134_1_1 elevenThreeOrbitOK134_1_0 elevenThreeOrbitOK134_1_1

theorem elevenThreeOrbitOK134_1 : ∀ q∈elevenThreeWires134_1, orbitChoiceValid elevenThreeShape134 elevenThreeFix134_1 146 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape134 elevenThreeFix134_1 146 q (by decide +kernel) (elevenThreeOrbitOK134_1Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
