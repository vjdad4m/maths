import CardinalityElevenThreeTree6Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK6_1_0 : ∀ q∈elevenThreeWires6_1_0, orbitChoiceFast elevenThreeShape6 elevenThreeFix6_1 385 q := by decide +kernel
private theorem elevenThreeOrbitOK6_1_1 : ∀ q∈elevenThreeWires6_1_1, orbitChoiceFast elevenThreeShape6 elevenThreeFix6_1 385 q := by decide +kernel
private theorem elevenThreeOrbitOK6_1_2 : ∀ q∈elevenThreeWires6_1_2, orbitChoiceFast elevenThreeShape6 elevenThreeFix6_1 385 q := by decide +kernel
private theorem elevenThreeOrbitOK6_1Suffix1 : ∀ q∈elevenThreeWires6_1Suffix1, orbitChoiceFast elevenThreeShape6 elevenThreeFix6_1 385 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape6 elevenThreeFix6_1 385 q) elevenThreeWires6_1_1 elevenThreeWires6_1_2 elevenThreeOrbitOK6_1_1 elevenThreeOrbitOK6_1_2
private theorem elevenThreeOrbitOK6_1Suffix0 : ∀ q∈elevenThreeWires6_1Suffix0, orbitChoiceFast elevenThreeShape6 elevenThreeFix6_1 385 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape6 elevenThreeFix6_1 385 q) elevenThreeWires6_1_0 elevenThreeWires6_1Suffix1 elevenThreeOrbitOK6_1_0 elevenThreeOrbitOK6_1Suffix1

theorem elevenThreeOrbitOK6_1 : ∀ q∈elevenThreeWires6_1, orbitChoiceValid elevenThreeShape6 elevenThreeFix6_1 385 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape6 elevenThreeFix6_1 385 q (by decide +kernel) (elevenThreeOrbitOK6_1Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
