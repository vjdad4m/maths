import CardinalityElevenThreeTree127Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK127_17_0 : ∀ q∈elevenThreeWires127_17_0, orbitChoiceFast elevenThreeShape127 elevenThreeFix127_17 352 q := by decide +kernel
private theorem elevenThreeOrbitOK127_17_1 : ∀ q∈elevenThreeWires127_17_1, orbitChoiceFast elevenThreeShape127 elevenThreeFix127_17 352 q := by decide +kernel
private theorem elevenThreeOrbitOK127_17Suffix0 : ∀ q∈elevenThreeWires127_17Suffix0, orbitChoiceFast elevenThreeShape127 elevenThreeFix127_17 352 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape127 elevenThreeFix127_17 352 q) elevenThreeWires127_17_0 elevenThreeWires127_17_1 elevenThreeOrbitOK127_17_0 elevenThreeOrbitOK127_17_1

theorem elevenThreeOrbitOK127_17 : ∀ q∈elevenThreeWires127_17, orbitChoiceValid elevenThreeShape127 elevenThreeFix127_17 352 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape127 elevenThreeFix127_17 352 q (by decide +kernel) (elevenThreeOrbitOK127_17Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
