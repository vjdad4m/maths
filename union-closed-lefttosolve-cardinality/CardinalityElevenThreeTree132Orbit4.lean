import CardinalityElevenThreeTree132Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK132_4_0 : ∀ q∈elevenThreeWires132_4_0, orbitChoiceFast elevenThreeShape132 elevenThreeFix132_4 138 q := by decide +kernel
private theorem elevenThreeOrbitOK132_4_1 : ∀ q∈elevenThreeWires132_4_1, orbitChoiceFast elevenThreeShape132 elevenThreeFix132_4 138 q := by decide +kernel
private theorem elevenThreeOrbitOK132_4Suffix0 : ∀ q∈elevenThreeWires132_4Suffix0, orbitChoiceFast elevenThreeShape132 elevenThreeFix132_4 138 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape132 elevenThreeFix132_4 138 q) elevenThreeWires132_4_0 elevenThreeWires132_4_1 elevenThreeOrbitOK132_4_0 elevenThreeOrbitOK132_4_1

theorem elevenThreeOrbitOK132_4 : ∀ q∈elevenThreeWires132_4, orbitChoiceValid elevenThreeShape132 elevenThreeFix132_4 138 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape132 elevenThreeFix132_4 138 q (by decide +kernel) (elevenThreeOrbitOK132_4Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
