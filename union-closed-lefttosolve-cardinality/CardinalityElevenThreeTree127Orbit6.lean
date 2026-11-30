import CardinalityElevenThreeTree127Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK127_6_0 : ∀ q∈elevenThreeWires127_6_0, orbitChoiceFast elevenThreeShape127 elevenThreeFix127_6 226 q := by decide +kernel
private theorem elevenThreeOrbitOK127_6_1 : ∀ q∈elevenThreeWires127_6_1, orbitChoiceFast elevenThreeShape127 elevenThreeFix127_6 226 q := by decide +kernel
private theorem elevenThreeOrbitOK127_6_2 : ∀ q∈elevenThreeWires127_6_2, orbitChoiceFast elevenThreeShape127 elevenThreeFix127_6 226 q := by decide +kernel
private theorem elevenThreeOrbitOK127_6Suffix1 : ∀ q∈elevenThreeWires127_6Suffix1, orbitChoiceFast elevenThreeShape127 elevenThreeFix127_6 226 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape127 elevenThreeFix127_6 226 q) elevenThreeWires127_6_1 elevenThreeWires127_6_2 elevenThreeOrbitOK127_6_1 elevenThreeOrbitOK127_6_2
private theorem elevenThreeOrbitOK127_6Suffix0 : ∀ q∈elevenThreeWires127_6Suffix0, orbitChoiceFast elevenThreeShape127 elevenThreeFix127_6 226 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape127 elevenThreeFix127_6 226 q) elevenThreeWires127_6_0 elevenThreeWires127_6Suffix1 elevenThreeOrbitOK127_6_0 elevenThreeOrbitOK127_6Suffix1

theorem elevenThreeOrbitOK127_6 : ∀ q∈elevenThreeWires127_6, orbitChoiceValid elevenThreeShape127 elevenThreeFix127_6 226 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape127 elevenThreeFix127_6 226 q (by decide +kernel) (elevenThreeOrbitOK127_6Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
