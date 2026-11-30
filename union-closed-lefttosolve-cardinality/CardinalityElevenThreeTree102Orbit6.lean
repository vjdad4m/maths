import CardinalityElevenThreeTree102Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK102_6_0 : ∀ q∈elevenThreeWires102_6_0, orbitChoiceFast elevenThreeShape102 elevenThreeFix102_6 49 q := by decide +kernel
private theorem elevenThreeOrbitOK102_6_1 : ∀ q∈elevenThreeWires102_6_1, orbitChoiceFast elevenThreeShape102 elevenThreeFix102_6 49 q := by decide +kernel
private theorem elevenThreeOrbitOK102_6_2 : ∀ q∈elevenThreeWires102_6_2, orbitChoiceFast elevenThreeShape102 elevenThreeFix102_6 49 q := by decide +kernel
private theorem elevenThreeOrbitOK102_6Suffix1 : ∀ q∈elevenThreeWires102_6Suffix1, orbitChoiceFast elevenThreeShape102 elevenThreeFix102_6 49 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape102 elevenThreeFix102_6 49 q) elevenThreeWires102_6_1 elevenThreeWires102_6_2 elevenThreeOrbitOK102_6_1 elevenThreeOrbitOK102_6_2
private theorem elevenThreeOrbitOK102_6Suffix0 : ∀ q∈elevenThreeWires102_6Suffix0, orbitChoiceFast elevenThreeShape102 elevenThreeFix102_6 49 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape102 elevenThreeFix102_6 49 q) elevenThreeWires102_6_0 elevenThreeWires102_6Suffix1 elevenThreeOrbitOK102_6_0 elevenThreeOrbitOK102_6Suffix1

theorem elevenThreeOrbitOK102_6 : ∀ q∈elevenThreeWires102_6, orbitChoiceValid elevenThreeShape102 elevenThreeFix102_6 49 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape102 elevenThreeFix102_6 49 q (by decide +kernel) (elevenThreeOrbitOK102_6Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
