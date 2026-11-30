import CardinalityElevenThreeTree127Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK127_2_0 : ∀ q∈elevenThreeWires127_2_0, orbitChoiceFast elevenThreeShape127 elevenThreeFix127_2 104 q := by decide +kernel
private theorem elevenThreeOrbitOK127_2_1 : ∀ q∈elevenThreeWires127_2_1, orbitChoiceFast elevenThreeShape127 elevenThreeFix127_2 104 q := by decide +kernel
private theorem elevenThreeOrbitOK127_2Suffix0 : ∀ q∈elevenThreeWires127_2Suffix0, orbitChoiceFast elevenThreeShape127 elevenThreeFix127_2 104 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape127 elevenThreeFix127_2 104 q) elevenThreeWires127_2_0 elevenThreeWires127_2_1 elevenThreeOrbitOK127_2_0 elevenThreeOrbitOK127_2_1

theorem elevenThreeOrbitOK127_2 : ∀ q∈elevenThreeWires127_2, orbitChoiceValid elevenThreeShape127 elevenThreeFix127_2 104 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape127 elevenThreeFix127_2 104 q (by decide +kernel) (elevenThreeOrbitOK127_2Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
