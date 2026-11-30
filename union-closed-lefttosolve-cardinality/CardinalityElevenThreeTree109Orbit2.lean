import CardinalityElevenThreeTree109Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK109_2_0 : ∀ q∈elevenThreeWires109_2_0, orbitChoiceFast elevenThreeShape109 elevenThreeFix109_2 101 q := by decide +kernel
private theorem elevenThreeOrbitOK109_2_1 : ∀ q∈elevenThreeWires109_2_1, orbitChoiceFast elevenThreeShape109 elevenThreeFix109_2 101 q := by decide +kernel
private theorem elevenThreeOrbitOK109_2Suffix0 : ∀ q∈elevenThreeWires109_2Suffix0, orbitChoiceFast elevenThreeShape109 elevenThreeFix109_2 101 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape109 elevenThreeFix109_2 101 q) elevenThreeWires109_2_0 elevenThreeWires109_2_1 elevenThreeOrbitOK109_2_0 elevenThreeOrbitOK109_2_1

theorem elevenThreeOrbitOK109_2 : ∀ q∈elevenThreeWires109_2, orbitChoiceValid elevenThreeShape109 elevenThreeFix109_2 101 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape109 elevenThreeFix109_2 101 q (by decide +kernel) (elevenThreeOrbitOK109_2Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
