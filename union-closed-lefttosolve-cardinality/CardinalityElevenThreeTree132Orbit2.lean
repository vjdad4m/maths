import CardinalityElevenThreeTree132Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK132_2_0 : ∀ q∈elevenThreeWires132_2_0, orbitChoiceFast elevenThreeShape132 elevenThreeFix132_2 408 q := by decide +kernel
private theorem elevenThreeOrbitOK132_2_1 : ∀ q∈elevenThreeWires132_2_1, orbitChoiceFast elevenThreeShape132 elevenThreeFix132_2 408 q := by decide +kernel
private theorem elevenThreeOrbitOK132_2_2 : ∀ q∈elevenThreeWires132_2_2, orbitChoiceFast elevenThreeShape132 elevenThreeFix132_2 408 q := by decide +kernel
private theorem elevenThreeOrbitOK132_2Suffix1 : ∀ q∈elevenThreeWires132_2Suffix1, orbitChoiceFast elevenThreeShape132 elevenThreeFix132_2 408 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape132 elevenThreeFix132_2 408 q) elevenThreeWires132_2_1 elevenThreeWires132_2_2 elevenThreeOrbitOK132_2_1 elevenThreeOrbitOK132_2_2
private theorem elevenThreeOrbitOK132_2Suffix0 : ∀ q∈elevenThreeWires132_2Suffix0, orbitChoiceFast elevenThreeShape132 elevenThreeFix132_2 408 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape132 elevenThreeFix132_2 408 q) elevenThreeWires132_2_0 elevenThreeWires132_2Suffix1 elevenThreeOrbitOK132_2_0 elevenThreeOrbitOK132_2Suffix1

theorem elevenThreeOrbitOK132_2 : ∀ q∈elevenThreeWires132_2, orbitChoiceValid elevenThreeShape132 elevenThreeFix132_2 408 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape132 elevenThreeFix132_2 408 q (by decide +kernel) (elevenThreeOrbitOK132_2Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
