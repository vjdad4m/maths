import CardinalityElevenThreeTree135Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK135_4_0 : ∀ q∈elevenThreeWires135_4_0, orbitChoiceFast elevenThreeShape135 elevenThreeFix135_4 784 q := by decide +kernel
private theorem elevenThreeOrbitOK135_4_1 : ∀ q∈elevenThreeWires135_4_1, orbitChoiceFast elevenThreeShape135 elevenThreeFix135_4 784 q := by decide +kernel
private theorem elevenThreeOrbitOK135_4Suffix0 : ∀ q∈elevenThreeWires135_4Suffix0, orbitChoiceFast elevenThreeShape135 elevenThreeFix135_4 784 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape135 elevenThreeFix135_4 784 q) elevenThreeWires135_4_0 elevenThreeWires135_4_1 elevenThreeOrbitOK135_4_0 elevenThreeOrbitOK135_4_1

theorem elevenThreeOrbitOK135_4 : ∀ q∈elevenThreeWires135_4, orbitChoiceValid elevenThreeShape135 elevenThreeFix135_4 784 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape135 elevenThreeFix135_4 784 q (by decide +kernel) (elevenThreeOrbitOK135_4Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
