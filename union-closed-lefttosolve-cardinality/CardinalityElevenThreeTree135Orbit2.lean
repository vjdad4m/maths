import CardinalityElevenThreeTree135Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK135_2_0 : ∀ q∈elevenThreeWires135_2_0, orbitChoiceFast elevenThreeShape135 elevenThreeFix135_2 786 q := by decide +kernel
private theorem elevenThreeOrbitOK135_2_1 : ∀ q∈elevenThreeWires135_2_1, orbitChoiceFast elevenThreeShape135 elevenThreeFix135_2 786 q := by decide +kernel
private theorem elevenThreeOrbitOK135_2_2 : ∀ q∈elevenThreeWires135_2_2, orbitChoiceFast elevenThreeShape135 elevenThreeFix135_2 786 q := by decide +kernel
private theorem elevenThreeOrbitOK135_2Suffix1 : ∀ q∈elevenThreeWires135_2Suffix1, orbitChoiceFast elevenThreeShape135 elevenThreeFix135_2 786 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape135 elevenThreeFix135_2 786 q) elevenThreeWires135_2_1 elevenThreeWires135_2_2 elevenThreeOrbitOK135_2_1 elevenThreeOrbitOK135_2_2
private theorem elevenThreeOrbitOK135_2Suffix0 : ∀ q∈elevenThreeWires135_2Suffix0, orbitChoiceFast elevenThreeShape135 elevenThreeFix135_2 786 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape135 elevenThreeFix135_2 786 q) elevenThreeWires135_2_0 elevenThreeWires135_2Suffix1 elevenThreeOrbitOK135_2_0 elevenThreeOrbitOK135_2Suffix1

theorem elevenThreeOrbitOK135_2 : ∀ q∈elevenThreeWires135_2, orbitChoiceValid elevenThreeShape135 elevenThreeFix135_2 786 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape135 elevenThreeFix135_2 786 q (by decide +kernel) (elevenThreeOrbitOK135_2Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
