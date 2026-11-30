import CardinalityElevenThreeTree6Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK6_2_0 : ∀ q∈elevenThreeWires6_2_0, orbitChoiceFast elevenThreeShape6 elevenThreeFix6_2 387 q := by decide +kernel
private theorem elevenThreeOrbitOK6_2_1 : ∀ q∈elevenThreeWires6_2_1, orbitChoiceFast elevenThreeShape6 elevenThreeFix6_2 387 q := by decide +kernel
private theorem elevenThreeOrbitOK6_2_2 : ∀ q∈elevenThreeWires6_2_2, orbitChoiceFast elevenThreeShape6 elevenThreeFix6_2 387 q := by decide +kernel
private theorem elevenThreeOrbitOK6_2Suffix1 : ∀ q∈elevenThreeWires6_2Suffix1, orbitChoiceFast elevenThreeShape6 elevenThreeFix6_2 387 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape6 elevenThreeFix6_2 387 q) elevenThreeWires6_2_1 elevenThreeWires6_2_2 elevenThreeOrbitOK6_2_1 elevenThreeOrbitOK6_2_2
private theorem elevenThreeOrbitOK6_2Suffix0 : ∀ q∈elevenThreeWires6_2Suffix0, orbitChoiceFast elevenThreeShape6 elevenThreeFix6_2 387 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape6 elevenThreeFix6_2 387 q) elevenThreeWires6_2_0 elevenThreeWires6_2Suffix1 elevenThreeOrbitOK6_2_0 elevenThreeOrbitOK6_2Suffix1

theorem elevenThreeOrbitOK6_2 : ∀ q∈elevenThreeWires6_2, orbitChoiceValid elevenThreeShape6 elevenThreeFix6_2 387 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape6 elevenThreeFix6_2 387 q (by decide +kernel) (elevenThreeOrbitOK6_2Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
