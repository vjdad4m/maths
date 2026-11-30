import CardinalityElevenThreeTree6Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK6_3_0 : ∀ q∈elevenThreeWires6_3_0, orbitChoiceFast elevenThreeShape6 elevenThreeFix6_3 131 q := by decide +kernel
private theorem elevenThreeOrbitOK6_3_1 : ∀ q∈elevenThreeWires6_3_1, orbitChoiceFast elevenThreeShape6 elevenThreeFix6_3 131 q := by decide +kernel
private theorem elevenThreeOrbitOK6_3Suffix0 : ∀ q∈elevenThreeWires6_3Suffix0, orbitChoiceFast elevenThreeShape6 elevenThreeFix6_3 131 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape6 elevenThreeFix6_3 131 q) elevenThreeWires6_3_0 elevenThreeWires6_3_1 elevenThreeOrbitOK6_3_0 elevenThreeOrbitOK6_3_1

theorem elevenThreeOrbitOK6_3 : ∀ q∈elevenThreeWires6_3, orbitChoiceValid elevenThreeShape6 elevenThreeFix6_3 131 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape6 elevenThreeFix6_3 131 q (by decide +kernel) (elevenThreeOrbitOK6_3Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
