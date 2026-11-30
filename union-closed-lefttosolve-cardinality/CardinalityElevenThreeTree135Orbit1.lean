import CardinalityElevenThreeTree135Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK135_1_0 : ∀ q∈elevenThreeWires135_1_0, orbitChoiceFast elevenThreeShape135 elevenThreeFix135_1 274 q := by decide +kernel
private theorem elevenThreeOrbitOK135_1_1 : ∀ q∈elevenThreeWires135_1_1, orbitChoiceFast elevenThreeShape135 elevenThreeFix135_1 274 q := by decide +kernel
private theorem elevenThreeOrbitOK135_1_2 : ∀ q∈elevenThreeWires135_1_2, orbitChoiceFast elevenThreeShape135 elevenThreeFix135_1 274 q := by decide +kernel
private theorem elevenThreeOrbitOK135_1Suffix1 : ∀ q∈elevenThreeWires135_1Suffix1, orbitChoiceFast elevenThreeShape135 elevenThreeFix135_1 274 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape135 elevenThreeFix135_1 274 q) elevenThreeWires135_1_1 elevenThreeWires135_1_2 elevenThreeOrbitOK135_1_1 elevenThreeOrbitOK135_1_2
private theorem elevenThreeOrbitOK135_1Suffix0 : ∀ q∈elevenThreeWires135_1Suffix0, orbitChoiceFast elevenThreeShape135 elevenThreeFix135_1 274 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape135 elevenThreeFix135_1 274 q) elevenThreeWires135_1_0 elevenThreeWires135_1Suffix1 elevenThreeOrbitOK135_1_0 elevenThreeOrbitOK135_1Suffix1

theorem elevenThreeOrbitOK135_1 : ∀ q∈elevenThreeWires135_1, orbitChoiceValid elevenThreeShape135 elevenThreeFix135_1 274 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape135 elevenThreeFix135_1 274 q (by decide +kernel) (elevenThreeOrbitOK135_1Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
