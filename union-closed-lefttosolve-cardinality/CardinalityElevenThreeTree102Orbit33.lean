import CardinalityElevenThreeTree102Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK102_33_0 : ∀ q∈elevenThreeWires102_33_0, orbitChoiceFast elevenThreeShape102 elevenThreeFix102_33 400 q := by decide +kernel
private theorem elevenThreeOrbitOK102_33_1 : ∀ q∈elevenThreeWires102_33_1, orbitChoiceFast elevenThreeShape102 elevenThreeFix102_33 400 q := by decide +kernel
private theorem elevenThreeOrbitOK102_33_2 : ∀ q∈elevenThreeWires102_33_2, orbitChoiceFast elevenThreeShape102 elevenThreeFix102_33 400 q := by decide +kernel
private theorem elevenThreeOrbitOK102_33Suffix1 : ∀ q∈elevenThreeWires102_33Suffix1, orbitChoiceFast elevenThreeShape102 elevenThreeFix102_33 400 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape102 elevenThreeFix102_33 400 q) elevenThreeWires102_33_1 elevenThreeWires102_33_2 elevenThreeOrbitOK102_33_1 elevenThreeOrbitOK102_33_2
private theorem elevenThreeOrbitOK102_33Suffix0 : ∀ q∈elevenThreeWires102_33Suffix0, orbitChoiceFast elevenThreeShape102 elevenThreeFix102_33 400 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape102 elevenThreeFix102_33 400 q) elevenThreeWires102_33_0 elevenThreeWires102_33Suffix1 elevenThreeOrbitOK102_33_0 elevenThreeOrbitOK102_33Suffix1

theorem elevenThreeOrbitOK102_33 : ∀ q∈elevenThreeWires102_33, orbitChoiceValid elevenThreeShape102 elevenThreeFix102_33 400 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape102 elevenThreeFix102_33 400 q (by decide +kernel) (elevenThreeOrbitOK102_33Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
