import CardinalityElevenThreeTree102Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK102_2_0 : ∀ q∈elevenThreeWires102_2_0, orbitChoiceFast elevenThreeShape102 elevenThreeFix102_2 240 q := by decide +kernel
private theorem elevenThreeOrbitOK102_2_1 : ∀ q∈elevenThreeWires102_2_1, orbitChoiceFast elevenThreeShape102 elevenThreeFix102_2 240 q := by decide +kernel
private theorem elevenThreeOrbitOK102_2_2 : ∀ q∈elevenThreeWires102_2_2, orbitChoiceFast elevenThreeShape102 elevenThreeFix102_2 240 q := by decide +kernel
private theorem elevenThreeOrbitOK102_2_3 : ∀ q∈elevenThreeWires102_2_3, orbitChoiceFast elevenThreeShape102 elevenThreeFix102_2 240 q := by decide +kernel
private theorem elevenThreeOrbitOK102_2_4 : ∀ q∈elevenThreeWires102_2_4, orbitChoiceFast elevenThreeShape102 elevenThreeFix102_2 240 q := by decide +kernel
private theorem elevenThreeOrbitOK102_2Suffix3 : ∀ q∈elevenThreeWires102_2Suffix3, orbitChoiceFast elevenThreeShape102 elevenThreeFix102_2 240 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape102 elevenThreeFix102_2 240 q) elevenThreeWires102_2_3 elevenThreeWires102_2_4 elevenThreeOrbitOK102_2_3 elevenThreeOrbitOK102_2_4
private theorem elevenThreeOrbitOK102_2Suffix2 : ∀ q∈elevenThreeWires102_2Suffix2, orbitChoiceFast elevenThreeShape102 elevenThreeFix102_2 240 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape102 elevenThreeFix102_2 240 q) elevenThreeWires102_2_2 elevenThreeWires102_2Suffix3 elevenThreeOrbitOK102_2_2 elevenThreeOrbitOK102_2Suffix3
private theorem elevenThreeOrbitOK102_2Suffix1 : ∀ q∈elevenThreeWires102_2Suffix1, orbitChoiceFast elevenThreeShape102 elevenThreeFix102_2 240 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape102 elevenThreeFix102_2 240 q) elevenThreeWires102_2_1 elevenThreeWires102_2Suffix2 elevenThreeOrbitOK102_2_1 elevenThreeOrbitOK102_2Suffix2
private theorem elevenThreeOrbitOK102_2Suffix0 : ∀ q∈elevenThreeWires102_2Suffix0, orbitChoiceFast elevenThreeShape102 elevenThreeFix102_2 240 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape102 elevenThreeFix102_2 240 q) elevenThreeWires102_2_0 elevenThreeWires102_2Suffix1 elevenThreeOrbitOK102_2_0 elevenThreeOrbitOK102_2Suffix1

theorem elevenThreeOrbitOK102_2 : ∀ q∈elevenThreeWires102_2, orbitChoiceValid elevenThreeShape102 elevenThreeFix102_2 240 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape102 elevenThreeFix102_2 240 q (by decide +kernel) (elevenThreeOrbitOK102_2Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
