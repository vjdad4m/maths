import CardinalityElevenThreeTree102Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK102_36_0 : ∀ q∈elevenThreeWires102_36_0, orbitChoiceFast elevenThreeShape102 elevenThreeFix102_36 404 q := by decide +kernel
private theorem elevenThreeOrbitOK102_36_1 : ∀ q∈elevenThreeWires102_36_1, orbitChoiceFast elevenThreeShape102 elevenThreeFix102_36 404 q := by decide +kernel
private theorem elevenThreeOrbitOK102_36_2 : ∀ q∈elevenThreeWires102_36_2, orbitChoiceFast elevenThreeShape102 elevenThreeFix102_36 404 q := by decide +kernel
private theorem elevenThreeOrbitOK102_36Suffix1 : ∀ q∈elevenThreeWires102_36Suffix1, orbitChoiceFast elevenThreeShape102 elevenThreeFix102_36 404 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape102 elevenThreeFix102_36 404 q) elevenThreeWires102_36_1 elevenThreeWires102_36_2 elevenThreeOrbitOK102_36_1 elevenThreeOrbitOK102_36_2
private theorem elevenThreeOrbitOK102_36Suffix0 : ∀ q∈elevenThreeWires102_36Suffix0, orbitChoiceFast elevenThreeShape102 elevenThreeFix102_36 404 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape102 elevenThreeFix102_36 404 q) elevenThreeWires102_36_0 elevenThreeWires102_36Suffix1 elevenThreeOrbitOK102_36_0 elevenThreeOrbitOK102_36Suffix1

theorem elevenThreeOrbitOK102_36 : ∀ q∈elevenThreeWires102_36, orbitChoiceValid elevenThreeShape102 elevenThreeFix102_36 404 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape102 elevenThreeFix102_36 404 q (by decide +kernel) (elevenThreeOrbitOK102_36Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
