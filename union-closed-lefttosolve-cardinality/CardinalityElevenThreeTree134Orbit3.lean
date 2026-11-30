import CardinalityElevenThreeTree134Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK134_3_0 : ∀ q∈elevenThreeWires134_3_0, orbitChoiceFast elevenThreeShape134 elevenThreeFix134_3 400 q := by decide +kernel
private theorem elevenThreeOrbitOK134_3_1 : ∀ q∈elevenThreeWires134_3_1, orbitChoiceFast elevenThreeShape134 elevenThreeFix134_3 400 q := by decide +kernel
private theorem elevenThreeOrbitOK134_3Suffix0 : ∀ q∈elevenThreeWires134_3Suffix0, orbitChoiceFast elevenThreeShape134 elevenThreeFix134_3 400 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape134 elevenThreeFix134_3 400 q) elevenThreeWires134_3_0 elevenThreeWires134_3_1 elevenThreeOrbitOK134_3_0 elevenThreeOrbitOK134_3_1

theorem elevenThreeOrbitOK134_3 : ∀ q∈elevenThreeWires134_3, orbitChoiceValid elevenThreeShape134 elevenThreeFix134_3 400 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape134 elevenThreeFix134_3 400 q (by decide +kernel) (elevenThreeOrbitOK134_3Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
