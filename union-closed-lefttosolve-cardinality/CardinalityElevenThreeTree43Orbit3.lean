import CardinalityElevenThreeTree43Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK43_3_0 : ∀ q∈elevenThreeWires43_3_0, orbitChoiceFast elevenThreeShape43 elevenThreeFix43_3 448 q := by decide +kernel
private theorem elevenThreeOrbitOK43_3_1 : ∀ q∈elevenThreeWires43_3_1, orbitChoiceFast elevenThreeShape43 elevenThreeFix43_3 448 q := by decide +kernel
private theorem elevenThreeOrbitOK43_3Suffix0 : ∀ q∈elevenThreeWires43_3Suffix0, orbitChoiceFast elevenThreeShape43 elevenThreeFix43_3 448 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape43 elevenThreeFix43_3 448 q) elevenThreeWires43_3_0 elevenThreeWires43_3_1 elevenThreeOrbitOK43_3_0 elevenThreeOrbitOK43_3_1

theorem elevenThreeOrbitOK43_3 : ∀ q∈elevenThreeWires43_3, orbitChoiceValid elevenThreeShape43 elevenThreeFix43_3 448 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape43 elevenThreeFix43_3 448 q (by decide +kernel) (elevenThreeOrbitOK43_3Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
