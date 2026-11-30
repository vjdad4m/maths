import CardinalityElevenThreeTree102Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK102_22_0 : ∀ q∈elevenThreeWires102_22_0, orbitChoiceFast elevenThreeShape102 elevenThreeFix102_22 785 q := by decide +kernel
private theorem elevenThreeOrbitOK102_22_1 : ∀ q∈elevenThreeWires102_22_1, orbitChoiceFast elevenThreeShape102 elevenThreeFix102_22 785 q := by decide +kernel
private theorem elevenThreeOrbitOK102_22Suffix0 : ∀ q∈elevenThreeWires102_22Suffix0, orbitChoiceFast elevenThreeShape102 elevenThreeFix102_22 785 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape102 elevenThreeFix102_22 785 q) elevenThreeWires102_22_0 elevenThreeWires102_22_1 elevenThreeOrbitOK102_22_0 elevenThreeOrbitOK102_22_1

theorem elevenThreeOrbitOK102_22 : ∀ q∈elevenThreeWires102_22, orbitChoiceValid elevenThreeShape102 elevenThreeFix102_22 785 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape102 elevenThreeFix102_22 785 q (by decide +kernel) (elevenThreeOrbitOK102_22Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
