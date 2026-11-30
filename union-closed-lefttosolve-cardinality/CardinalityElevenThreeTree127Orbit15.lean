import CardinalityElevenThreeTree127Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK127_15_0 : ∀ q∈elevenThreeWires127_15_0, orbitChoiceFast elevenThreeShape127 elevenThreeFix127_15 800 q := by decide +kernel
private theorem elevenThreeOrbitOK127_15_1 : ∀ q∈elevenThreeWires127_15_1, orbitChoiceFast elevenThreeShape127 elevenThreeFix127_15 800 q := by decide +kernel
private theorem elevenThreeOrbitOK127_15Suffix0 : ∀ q∈elevenThreeWires127_15Suffix0, orbitChoiceFast elevenThreeShape127 elevenThreeFix127_15 800 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape127 elevenThreeFix127_15 800 q) elevenThreeWires127_15_0 elevenThreeWires127_15_1 elevenThreeOrbitOK127_15_0 elevenThreeOrbitOK127_15_1

theorem elevenThreeOrbitOK127_15 : ∀ q∈elevenThreeWires127_15, orbitChoiceValid elevenThreeShape127 elevenThreeFix127_15 800 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape127 elevenThreeFix127_15 800 q (by decide +kernel) (elevenThreeOrbitOK127_15Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
