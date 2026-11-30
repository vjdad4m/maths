import CardinalityElevenThreeTree102Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK102_3_0 : ∀ q∈elevenThreeWires102_3_0, orbitChoiceFast elevenThreeShape102 elevenThreeFix102_3 113 q := by decide +kernel
private theorem elevenThreeOrbitOK102_3_1 : ∀ q∈elevenThreeWires102_3_1, orbitChoiceFast elevenThreeShape102 elevenThreeFix102_3 113 q := by decide +kernel
private theorem elevenThreeOrbitOK102_3_2 : ∀ q∈elevenThreeWires102_3_2, orbitChoiceFast elevenThreeShape102 elevenThreeFix102_3 113 q := by decide +kernel
private theorem elevenThreeOrbitOK102_3_3 : ∀ q∈elevenThreeWires102_3_3, orbitChoiceFast elevenThreeShape102 elevenThreeFix102_3 113 q := by decide +kernel
private theorem elevenThreeOrbitOK102_3_4 : ∀ q∈elevenThreeWires102_3_4, orbitChoiceFast elevenThreeShape102 elevenThreeFix102_3 113 q := by decide +kernel
private theorem elevenThreeOrbitOK102_3Suffix3 : ∀ q∈elevenThreeWires102_3Suffix3, orbitChoiceFast elevenThreeShape102 elevenThreeFix102_3 113 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape102 elevenThreeFix102_3 113 q) elevenThreeWires102_3_3 elevenThreeWires102_3_4 elevenThreeOrbitOK102_3_3 elevenThreeOrbitOK102_3_4
private theorem elevenThreeOrbitOK102_3Suffix2 : ∀ q∈elevenThreeWires102_3Suffix2, orbitChoiceFast elevenThreeShape102 elevenThreeFix102_3 113 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape102 elevenThreeFix102_3 113 q) elevenThreeWires102_3_2 elevenThreeWires102_3Suffix3 elevenThreeOrbitOK102_3_2 elevenThreeOrbitOK102_3Suffix3
private theorem elevenThreeOrbitOK102_3Suffix1 : ∀ q∈elevenThreeWires102_3Suffix1, orbitChoiceFast elevenThreeShape102 elevenThreeFix102_3 113 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape102 elevenThreeFix102_3 113 q) elevenThreeWires102_3_1 elevenThreeWires102_3Suffix2 elevenThreeOrbitOK102_3_1 elevenThreeOrbitOK102_3Suffix2
private theorem elevenThreeOrbitOK102_3Suffix0 : ∀ q∈elevenThreeWires102_3Suffix0, orbitChoiceFast elevenThreeShape102 elevenThreeFix102_3 113 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape102 elevenThreeFix102_3 113 q) elevenThreeWires102_3_0 elevenThreeWires102_3Suffix1 elevenThreeOrbitOK102_3_0 elevenThreeOrbitOK102_3Suffix1

theorem elevenThreeOrbitOK102_3 : ∀ q∈elevenThreeWires102_3, orbitChoiceValid elevenThreeShape102 elevenThreeFix102_3 113 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape102 elevenThreeFix102_3 113 q (by decide +kernel) (elevenThreeOrbitOK102_3Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
