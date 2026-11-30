import CardinalityElevenThreeTree102Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK102_13_0 : ∀ q∈elevenThreeWires102_13_0, orbitChoiceFast elevenThreeShape102 elevenThreeFix102_13 401 q := by decide +kernel
private theorem elevenThreeOrbitOK102_13_1 : ∀ q∈elevenThreeWires102_13_1, orbitChoiceFast elevenThreeShape102 elevenThreeFix102_13 401 q := by decide +kernel
private theorem elevenThreeOrbitOK102_13_2 : ∀ q∈elevenThreeWires102_13_2, orbitChoiceFast elevenThreeShape102 elevenThreeFix102_13 401 q := by decide +kernel
private theorem elevenThreeOrbitOK102_13Suffix1 : ∀ q∈elevenThreeWires102_13Suffix1, orbitChoiceFast elevenThreeShape102 elevenThreeFix102_13 401 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape102 elevenThreeFix102_13 401 q) elevenThreeWires102_13_1 elevenThreeWires102_13_2 elevenThreeOrbitOK102_13_1 elevenThreeOrbitOK102_13_2
private theorem elevenThreeOrbitOK102_13Suffix0 : ∀ q∈elevenThreeWires102_13Suffix0, orbitChoiceFast elevenThreeShape102 elevenThreeFix102_13 401 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape102 elevenThreeFix102_13 401 q) elevenThreeWires102_13_0 elevenThreeWires102_13Suffix1 elevenThreeOrbitOK102_13_0 elevenThreeOrbitOK102_13Suffix1

theorem elevenThreeOrbitOK102_13 : ∀ q∈elevenThreeWires102_13, orbitChoiceValid elevenThreeShape102 elevenThreeFix102_13 401 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape102 elevenThreeFix102_13 401 q (by decide +kernel) (elevenThreeOrbitOK102_13Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
