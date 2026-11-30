import CardinalityElevenThreeTree132Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK132_1_0 : ∀ q∈elevenThreeWires132_1_0, orbitChoiceFast elevenThreeShape132 elevenThreeFix132_1 392 q := by decide +kernel
private theorem elevenThreeOrbitOK132_1_1 : ∀ q∈elevenThreeWires132_1_1, orbitChoiceFast elevenThreeShape132 elevenThreeFix132_1 392 q := by decide +kernel
private theorem elevenThreeOrbitOK132_1_2 : ∀ q∈elevenThreeWires132_1_2, orbitChoiceFast elevenThreeShape132 elevenThreeFix132_1 392 q := by decide +kernel
private theorem elevenThreeOrbitOK132_1Suffix1 : ∀ q∈elevenThreeWires132_1Suffix1, orbitChoiceFast elevenThreeShape132 elevenThreeFix132_1 392 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape132 elevenThreeFix132_1 392 q) elevenThreeWires132_1_1 elevenThreeWires132_1_2 elevenThreeOrbitOK132_1_1 elevenThreeOrbitOK132_1_2
private theorem elevenThreeOrbitOK132_1Suffix0 : ∀ q∈elevenThreeWires132_1Suffix0, orbitChoiceFast elevenThreeShape132 elevenThreeFix132_1 392 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape132 elevenThreeFix132_1 392 q) elevenThreeWires132_1_0 elevenThreeWires132_1Suffix1 elevenThreeOrbitOK132_1_0 elevenThreeOrbitOK132_1Suffix1

theorem elevenThreeOrbitOK132_1 : ∀ q∈elevenThreeWires132_1, orbitChoiceValid elevenThreeShape132 elevenThreeFix132_1 392 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape132 elevenThreeFix132_1 392 q (by decide +kernel) (elevenThreeOrbitOK132_1Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
