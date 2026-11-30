import CardinalityElevenThreeTree43Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK43_2_0 : ∀ q∈elevenThreeWires43_2_0, orbitChoiceFast elevenThreeShape43 elevenThreeFix43_2 449 q := by decide +kernel
private theorem elevenThreeOrbitOK43_2_1 : ∀ q∈elevenThreeWires43_2_1, orbitChoiceFast elevenThreeShape43 elevenThreeFix43_2 449 q := by decide +kernel
private theorem elevenThreeOrbitOK43_2_2 : ∀ q∈elevenThreeWires43_2_2, orbitChoiceFast elevenThreeShape43 elevenThreeFix43_2 449 q := by decide +kernel
private theorem elevenThreeOrbitOK43_2Suffix1 : ∀ q∈elevenThreeWires43_2Suffix1, orbitChoiceFast elevenThreeShape43 elevenThreeFix43_2 449 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape43 elevenThreeFix43_2 449 q) elevenThreeWires43_2_1 elevenThreeWires43_2_2 elevenThreeOrbitOK43_2_1 elevenThreeOrbitOK43_2_2
private theorem elevenThreeOrbitOK43_2Suffix0 : ∀ q∈elevenThreeWires43_2Suffix0, orbitChoiceFast elevenThreeShape43 elevenThreeFix43_2 449 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape43 elevenThreeFix43_2 449 q) elevenThreeWires43_2_0 elevenThreeWires43_2Suffix1 elevenThreeOrbitOK43_2_0 elevenThreeOrbitOK43_2Suffix1

theorem elevenThreeOrbitOK43_2 : ∀ q∈elevenThreeWires43_2, orbitChoiceValid elevenThreeShape43 elevenThreeFix43_2 449 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape43 elevenThreeFix43_2 449 q (by decide +kernel) (elevenThreeOrbitOK43_2Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
