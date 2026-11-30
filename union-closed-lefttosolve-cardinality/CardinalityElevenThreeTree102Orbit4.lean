import CardinalityElevenThreeTree102Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK102_4_0 : ∀ q∈elevenThreeWires102_4_0, orbitChoiceFast elevenThreeShape102 elevenThreeFix102_4 241 q := by decide +kernel
private theorem elevenThreeOrbitOK102_4_1 : ∀ q∈elevenThreeWires102_4_1, orbitChoiceFast elevenThreeShape102 elevenThreeFix102_4 241 q := by decide +kernel
private theorem elevenThreeOrbitOK102_4_2 : ∀ q∈elevenThreeWires102_4_2, orbitChoiceFast elevenThreeShape102 elevenThreeFix102_4 241 q := by decide +kernel
private theorem elevenThreeOrbitOK102_4_3 : ∀ q∈elevenThreeWires102_4_3, orbitChoiceFast elevenThreeShape102 elevenThreeFix102_4 241 q := by decide +kernel
private theorem elevenThreeOrbitOK102_4_4 : ∀ q∈elevenThreeWires102_4_4, orbitChoiceFast elevenThreeShape102 elevenThreeFix102_4 241 q := by decide +kernel
private theorem elevenThreeOrbitOK102_4Suffix3 : ∀ q∈elevenThreeWires102_4Suffix3, orbitChoiceFast elevenThreeShape102 elevenThreeFix102_4 241 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape102 elevenThreeFix102_4 241 q) elevenThreeWires102_4_3 elevenThreeWires102_4_4 elevenThreeOrbitOK102_4_3 elevenThreeOrbitOK102_4_4
private theorem elevenThreeOrbitOK102_4Suffix2 : ∀ q∈elevenThreeWires102_4Suffix2, orbitChoiceFast elevenThreeShape102 elevenThreeFix102_4 241 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape102 elevenThreeFix102_4 241 q) elevenThreeWires102_4_2 elevenThreeWires102_4Suffix3 elevenThreeOrbitOK102_4_2 elevenThreeOrbitOK102_4Suffix3
private theorem elevenThreeOrbitOK102_4Suffix1 : ∀ q∈elevenThreeWires102_4Suffix1, orbitChoiceFast elevenThreeShape102 elevenThreeFix102_4 241 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape102 elevenThreeFix102_4 241 q) elevenThreeWires102_4_1 elevenThreeWires102_4Suffix2 elevenThreeOrbitOK102_4_1 elevenThreeOrbitOK102_4Suffix2
private theorem elevenThreeOrbitOK102_4Suffix0 : ∀ q∈elevenThreeWires102_4Suffix0, orbitChoiceFast elevenThreeShape102 elevenThreeFix102_4 241 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape102 elevenThreeFix102_4 241 q) elevenThreeWires102_4_0 elevenThreeWires102_4Suffix1 elevenThreeOrbitOK102_4_0 elevenThreeOrbitOK102_4Suffix1

theorem elevenThreeOrbitOK102_4 : ∀ q∈elevenThreeWires102_4, orbitChoiceValid elevenThreeShape102 elevenThreeFix102_4 241 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape102 elevenThreeFix102_4 241 q (by decide +kernel) (elevenThreeOrbitOK102_4Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
