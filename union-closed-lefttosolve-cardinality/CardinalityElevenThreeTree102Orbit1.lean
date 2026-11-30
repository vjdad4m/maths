import CardinalityElevenThreeTree102Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK102_1_0 : ∀ q∈elevenThreeWires102_1_0, orbitChoiceFast elevenThreeShape102 elevenThreeFix102_1 112 q := by decide +kernel
private theorem elevenThreeOrbitOK102_1_1 : ∀ q∈elevenThreeWires102_1_1, orbitChoiceFast elevenThreeShape102 elevenThreeFix102_1 112 q := by decide +kernel
private theorem elevenThreeOrbitOK102_1_2 : ∀ q∈elevenThreeWires102_1_2, orbitChoiceFast elevenThreeShape102 elevenThreeFix102_1 112 q := by decide +kernel
private theorem elevenThreeOrbitOK102_1_3 : ∀ q∈elevenThreeWires102_1_3, orbitChoiceFast elevenThreeShape102 elevenThreeFix102_1 112 q := by decide +kernel
private theorem elevenThreeOrbitOK102_1_4 : ∀ q∈elevenThreeWires102_1_4, orbitChoiceFast elevenThreeShape102 elevenThreeFix102_1 112 q := by decide +kernel
private theorem elevenThreeOrbitOK102_1Suffix3 : ∀ q∈elevenThreeWires102_1Suffix3, orbitChoiceFast elevenThreeShape102 elevenThreeFix102_1 112 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape102 elevenThreeFix102_1 112 q) elevenThreeWires102_1_3 elevenThreeWires102_1_4 elevenThreeOrbitOK102_1_3 elevenThreeOrbitOK102_1_4
private theorem elevenThreeOrbitOK102_1Suffix2 : ∀ q∈elevenThreeWires102_1Suffix2, orbitChoiceFast elevenThreeShape102 elevenThreeFix102_1 112 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape102 elevenThreeFix102_1 112 q) elevenThreeWires102_1_2 elevenThreeWires102_1Suffix3 elevenThreeOrbitOK102_1_2 elevenThreeOrbitOK102_1Suffix3
private theorem elevenThreeOrbitOK102_1Suffix1 : ∀ q∈elevenThreeWires102_1Suffix1, orbitChoiceFast elevenThreeShape102 elevenThreeFix102_1 112 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape102 elevenThreeFix102_1 112 q) elevenThreeWires102_1_1 elevenThreeWires102_1Suffix2 elevenThreeOrbitOK102_1_1 elevenThreeOrbitOK102_1Suffix2
private theorem elevenThreeOrbitOK102_1Suffix0 : ∀ q∈elevenThreeWires102_1Suffix0, orbitChoiceFast elevenThreeShape102 elevenThreeFix102_1 112 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape102 elevenThreeFix102_1 112 q) elevenThreeWires102_1_0 elevenThreeWires102_1Suffix1 elevenThreeOrbitOK102_1_0 elevenThreeOrbitOK102_1Suffix1

theorem elevenThreeOrbitOK102_1 : ∀ q∈elevenThreeWires102_1, orbitChoiceValid elevenThreeShape102 elevenThreeFix102_1 112 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape102 elevenThreeFix102_1 112 q (by decide +kernel) (elevenThreeOrbitOK102_1Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
