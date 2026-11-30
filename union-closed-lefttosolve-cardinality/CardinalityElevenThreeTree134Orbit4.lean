import CardinalityElevenThreeTree134Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK134_4_0 : ∀ q∈elevenThreeWires134_4_0, orbitChoiceFast elevenThreeShape134 elevenThreeFix134_4 386 q := by decide +kernel
private theorem elevenThreeOrbitOK134_4_1 : ∀ q∈elevenThreeWires134_4_1, orbitChoiceFast elevenThreeShape134 elevenThreeFix134_4 386 q := by decide +kernel
private theorem elevenThreeOrbitOK134_4Suffix0 : ∀ q∈elevenThreeWires134_4Suffix0, orbitChoiceFast elevenThreeShape134 elevenThreeFix134_4 386 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape134 elevenThreeFix134_4 386 q) elevenThreeWires134_4_0 elevenThreeWires134_4_1 elevenThreeOrbitOK134_4_0 elevenThreeOrbitOK134_4_1

theorem elevenThreeOrbitOK134_4 : ∀ q∈elevenThreeWires134_4, orbitChoiceValid elevenThreeShape134 elevenThreeFix134_4 386 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape134 elevenThreeFix134_4 386 q (by decide +kernel) (elevenThreeOrbitOK134_4Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
