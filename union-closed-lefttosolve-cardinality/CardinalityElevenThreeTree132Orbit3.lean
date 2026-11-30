import CardinalityElevenThreeTree132Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK132_3_0 : ∀ q∈elevenThreeWires132_3_0, orbitChoiceFast elevenThreeShape132 elevenThreeFix132_3 152 q := by decide +kernel
private theorem elevenThreeOrbitOK132_3_1 : ∀ q∈elevenThreeWires132_3_1, orbitChoiceFast elevenThreeShape132 elevenThreeFix132_3 152 q := by decide +kernel
private theorem elevenThreeOrbitOK132_3Suffix0 : ∀ q∈elevenThreeWires132_3Suffix0, orbitChoiceFast elevenThreeShape132 elevenThreeFix132_3 152 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape132 elevenThreeFix132_3 152 q) elevenThreeWires132_3_0 elevenThreeWires132_3_1 elevenThreeOrbitOK132_3_0 elevenThreeOrbitOK132_3_1

theorem elevenThreeOrbitOK132_3 : ∀ q∈elevenThreeWires132_3, orbitChoiceValid elevenThreeShape132 elevenThreeFix132_3 152 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape132 elevenThreeFix132_3 152 q (by decide +kernel) (elevenThreeOrbitOK132_3Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
