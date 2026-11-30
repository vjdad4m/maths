import CardinalityElevenThreeTree134Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK134_2_0 : ∀ q∈elevenThreeWires134_2_0, orbitChoiceFast elevenThreeShape134 elevenThreeFix134_2 402 q := by decide +kernel
private theorem elevenThreeOrbitOK134_2_1 : ∀ q∈elevenThreeWires134_2_1, orbitChoiceFast elevenThreeShape134 elevenThreeFix134_2 402 q := by decide +kernel
private theorem elevenThreeOrbitOK134_2_2 : ∀ q∈elevenThreeWires134_2_2, orbitChoiceFast elevenThreeShape134 elevenThreeFix134_2 402 q := by decide +kernel
private theorem elevenThreeOrbitOK134_2Suffix1 : ∀ q∈elevenThreeWires134_2Suffix1, orbitChoiceFast elevenThreeShape134 elevenThreeFix134_2 402 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape134 elevenThreeFix134_2 402 q) elevenThreeWires134_2_1 elevenThreeWires134_2_2 elevenThreeOrbitOK134_2_1 elevenThreeOrbitOK134_2_2
private theorem elevenThreeOrbitOK134_2Suffix0 : ∀ q∈elevenThreeWires134_2Suffix0, orbitChoiceFast elevenThreeShape134 elevenThreeFix134_2 402 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape134 elevenThreeFix134_2 402 q) elevenThreeWires134_2_0 elevenThreeWires134_2Suffix1 elevenThreeOrbitOK134_2_0 elevenThreeOrbitOK134_2Suffix1

theorem elevenThreeOrbitOK134_2 : ∀ q∈elevenThreeWires134_2, orbitChoiceValid elevenThreeShape134 elevenThreeFix134_2 402 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape134 elevenThreeFix134_2 402 q (by decide +kernel) (elevenThreeOrbitOK134_2Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
