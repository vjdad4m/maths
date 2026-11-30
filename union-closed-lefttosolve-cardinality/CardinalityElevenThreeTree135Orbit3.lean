import CardinalityElevenThreeTree135Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK135_3_0 : ∀ q∈elevenThreeWires135_3_0, orbitChoiceFast elevenThreeShape135 elevenThreeFix135_3 306 q := by decide +kernel
private theorem elevenThreeOrbitOK135_3_1 : ∀ q∈elevenThreeWires135_3_1, orbitChoiceFast elevenThreeShape135 elevenThreeFix135_3 306 q := by decide +kernel
private theorem elevenThreeOrbitOK135_3_2 : ∀ q∈elevenThreeWires135_3_2, orbitChoiceFast elevenThreeShape135 elevenThreeFix135_3 306 q := by decide +kernel
private theorem elevenThreeOrbitOK135_3Suffix1 : ∀ q∈elevenThreeWires135_3Suffix1, orbitChoiceFast elevenThreeShape135 elevenThreeFix135_3 306 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape135 elevenThreeFix135_3 306 q) elevenThreeWires135_3_1 elevenThreeWires135_3_2 elevenThreeOrbitOK135_3_1 elevenThreeOrbitOK135_3_2
private theorem elevenThreeOrbitOK135_3Suffix0 : ∀ q∈elevenThreeWires135_3Suffix0, orbitChoiceFast elevenThreeShape135 elevenThreeFix135_3 306 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape135 elevenThreeFix135_3 306 q) elevenThreeWires135_3_0 elevenThreeWires135_3Suffix1 elevenThreeOrbitOK135_3_0 elevenThreeOrbitOK135_3Suffix1

theorem elevenThreeOrbitOK135_3 : ∀ q∈elevenThreeWires135_3, orbitChoiceValid elevenThreeShape135 elevenThreeFix135_3 306 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape135 elevenThreeFix135_3 306 q (by decide +kernel) (elevenThreeOrbitOK135_3Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
