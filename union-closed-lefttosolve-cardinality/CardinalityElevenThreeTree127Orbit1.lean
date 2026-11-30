import CardinalityElevenThreeTree127Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK127_1_0 : ∀ q∈elevenThreeWires127_1_0, orbitChoiceFast elevenThreeShape127 elevenThreeFix127_1 224 q := by decide +kernel
private theorem elevenThreeOrbitOK127_1_1 : ∀ q∈elevenThreeWires127_1_1, orbitChoiceFast elevenThreeShape127 elevenThreeFix127_1 224 q := by decide +kernel
private theorem elevenThreeOrbitOK127_1_2 : ∀ q∈elevenThreeWires127_1_2, orbitChoiceFast elevenThreeShape127 elevenThreeFix127_1 224 q := by decide +kernel
private theorem elevenThreeOrbitOK127_1Suffix1 : ∀ q∈elevenThreeWires127_1Suffix1, orbitChoiceFast elevenThreeShape127 elevenThreeFix127_1 224 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape127 elevenThreeFix127_1 224 q) elevenThreeWires127_1_1 elevenThreeWires127_1_2 elevenThreeOrbitOK127_1_1 elevenThreeOrbitOK127_1_2
private theorem elevenThreeOrbitOK127_1Suffix0 : ∀ q∈elevenThreeWires127_1Suffix0, orbitChoiceFast elevenThreeShape127 elevenThreeFix127_1 224 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape127 elevenThreeFix127_1 224 q) elevenThreeWires127_1_0 elevenThreeWires127_1Suffix1 elevenThreeOrbitOK127_1_0 elevenThreeOrbitOK127_1Suffix1

theorem elevenThreeOrbitOK127_1 : ∀ q∈elevenThreeWires127_1, orbitChoiceValid elevenThreeShape127 elevenThreeFix127_1 224 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape127 elevenThreeFix127_1 224 q (by decide +kernel) (elevenThreeOrbitOK127_1Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
