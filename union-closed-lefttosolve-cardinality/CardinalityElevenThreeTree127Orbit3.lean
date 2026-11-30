import CardinalityElevenThreeTree127Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK127_3_0 : ∀ q∈elevenThreeWires127_3_0, orbitChoiceFast elevenThreeShape127 elevenThreeFix127_3 98 q := by decide +kernel
private theorem elevenThreeOrbitOK127_3_1 : ∀ q∈elevenThreeWires127_3_1, orbitChoiceFast elevenThreeShape127 elevenThreeFix127_3 98 q := by decide +kernel
private theorem elevenThreeOrbitOK127_3Suffix0 : ∀ q∈elevenThreeWires127_3Suffix0, orbitChoiceFast elevenThreeShape127 elevenThreeFix127_3 98 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape127 elevenThreeFix127_3 98 q) elevenThreeWires127_3_0 elevenThreeWires127_3_1 elevenThreeOrbitOK127_3_0 elevenThreeOrbitOK127_3_1

theorem elevenThreeOrbitOK127_3 : ∀ q∈elevenThreeWires127_3, orbitChoiceValid elevenThreeShape127 elevenThreeFix127_3 98 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape127 elevenThreeFix127_3 98 q (by decide +kernel) (elevenThreeOrbitOK127_3Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
