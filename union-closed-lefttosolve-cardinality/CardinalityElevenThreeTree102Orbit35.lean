import CardinalityElevenThreeTree102Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK102_35_0 : ∀ q∈elevenThreeWires102_35_0, orbitChoiceFast elevenThreeShape102 elevenThreeFix102_35 406 q := by decide +kernel
private theorem elevenThreeOrbitOK102_35_1 : ∀ q∈elevenThreeWires102_35_1, orbitChoiceFast elevenThreeShape102 elevenThreeFix102_35 406 q := by decide +kernel
private theorem elevenThreeOrbitOK102_35_2 : ∀ q∈elevenThreeWires102_35_2, orbitChoiceFast elevenThreeShape102 elevenThreeFix102_35 406 q := by decide +kernel
private theorem elevenThreeOrbitOK102_35Suffix1 : ∀ q∈elevenThreeWires102_35Suffix1, orbitChoiceFast elevenThreeShape102 elevenThreeFix102_35 406 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape102 elevenThreeFix102_35 406 q) elevenThreeWires102_35_1 elevenThreeWires102_35_2 elevenThreeOrbitOK102_35_1 elevenThreeOrbitOK102_35_2
private theorem elevenThreeOrbitOK102_35Suffix0 : ∀ q∈elevenThreeWires102_35Suffix0, orbitChoiceFast elevenThreeShape102 elevenThreeFix102_35 406 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape102 elevenThreeFix102_35 406 q) elevenThreeWires102_35_0 elevenThreeWires102_35Suffix1 elevenThreeOrbitOK102_35_0 elevenThreeOrbitOK102_35Suffix1

theorem elevenThreeOrbitOK102_35 : ∀ q∈elevenThreeWires102_35, orbitChoiceValid elevenThreeShape102 elevenThreeFix102_35 406 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape102 elevenThreeFix102_35 406 q (by decide +kernel) (elevenThreeOrbitOK102_35Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
