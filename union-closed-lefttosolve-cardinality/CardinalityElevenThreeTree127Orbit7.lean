import CardinalityElevenThreeTree127Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK127_7_0 : ∀ q∈elevenThreeWires127_7_0, orbitChoiceFast elevenThreeShape127 elevenThreeFix127_7 236 q := by decide +kernel
private theorem elevenThreeOrbitOK127_7_1 : ∀ q∈elevenThreeWires127_7_1, orbitChoiceFast elevenThreeShape127 elevenThreeFix127_7 236 q := by decide +kernel
private theorem elevenThreeOrbitOK127_7_2 : ∀ q∈elevenThreeWires127_7_2, orbitChoiceFast elevenThreeShape127 elevenThreeFix127_7 236 q := by decide +kernel
private theorem elevenThreeOrbitOK127_7Suffix1 : ∀ q∈elevenThreeWires127_7Suffix1, orbitChoiceFast elevenThreeShape127 elevenThreeFix127_7 236 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape127 elevenThreeFix127_7 236 q) elevenThreeWires127_7_1 elevenThreeWires127_7_2 elevenThreeOrbitOK127_7_1 elevenThreeOrbitOK127_7_2
private theorem elevenThreeOrbitOK127_7Suffix0 : ∀ q∈elevenThreeWires127_7Suffix0, orbitChoiceFast elevenThreeShape127 elevenThreeFix127_7 236 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape127 elevenThreeFix127_7 236 q) elevenThreeWires127_7_0 elevenThreeWires127_7Suffix1 elevenThreeOrbitOK127_7_0 elevenThreeOrbitOK127_7Suffix1

theorem elevenThreeOrbitOK127_7 : ∀ q∈elevenThreeWires127_7, orbitChoiceValid elevenThreeShape127 elevenThreeFix127_7 236 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape127 elevenThreeFix127_7 236 q (by decide +kernel) (elevenThreeOrbitOK127_7Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
