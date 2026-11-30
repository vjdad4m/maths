import CardinalityElevenThreeTree127Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK127_5_0 : ∀ q∈elevenThreeWires127_5_0, orbitChoiceFast elevenThreeShape127 elevenThreeFix127_5 232 q := by decide +kernel
private theorem elevenThreeOrbitOK127_5_1 : ∀ q∈elevenThreeWires127_5_1, orbitChoiceFast elevenThreeShape127 elevenThreeFix127_5 232 q := by decide +kernel
private theorem elevenThreeOrbitOK127_5_2 : ∀ q∈elevenThreeWires127_5_2, orbitChoiceFast elevenThreeShape127 elevenThreeFix127_5 232 q := by decide +kernel
private theorem elevenThreeOrbitOK127_5Suffix1 : ∀ q∈elevenThreeWires127_5Suffix1, orbitChoiceFast elevenThreeShape127 elevenThreeFix127_5 232 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape127 elevenThreeFix127_5 232 q) elevenThreeWires127_5_1 elevenThreeWires127_5_2 elevenThreeOrbitOK127_5_1 elevenThreeOrbitOK127_5_2
private theorem elevenThreeOrbitOK127_5Suffix0 : ∀ q∈elevenThreeWires127_5Suffix0, orbitChoiceFast elevenThreeShape127 elevenThreeFix127_5 232 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape127 elevenThreeFix127_5 232 q) elevenThreeWires127_5_0 elevenThreeWires127_5Suffix1 elevenThreeOrbitOK127_5_0 elevenThreeOrbitOK127_5Suffix1

theorem elevenThreeOrbitOK127_5 : ∀ q∈elevenThreeWires127_5, orbitChoiceValid elevenThreeShape127 elevenThreeFix127_5 232 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape127 elevenThreeFix127_5 232 q (by decide +kernel) (elevenThreeOrbitOK127_5Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
