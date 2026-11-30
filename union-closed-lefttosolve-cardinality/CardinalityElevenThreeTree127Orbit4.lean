import CardinalityElevenThreeTree127Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK127_4_0 : ∀ q∈elevenThreeWires127_4_0, orbitChoiceFast elevenThreeShape127 elevenThreeFix127_4 480 q := by decide +kernel
private theorem elevenThreeOrbitOK127_4_1 : ∀ q∈elevenThreeWires127_4_1, orbitChoiceFast elevenThreeShape127 elevenThreeFix127_4 480 q := by decide +kernel
private theorem elevenThreeOrbitOK127_4Suffix0 : ∀ q∈elevenThreeWires127_4Suffix0, orbitChoiceFast elevenThreeShape127 elevenThreeFix127_4 480 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape127 elevenThreeFix127_4 480 q) elevenThreeWires127_4_0 elevenThreeWires127_4_1 elevenThreeOrbitOK127_4_0 elevenThreeOrbitOK127_4_1

theorem elevenThreeOrbitOK127_4 : ∀ q∈elevenThreeWires127_4, orbitChoiceValid elevenThreeShape127 elevenThreeFix127_4 480 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape127 elevenThreeFix127_4 480 q (by decide +kernel) (elevenThreeOrbitOK127_4Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
