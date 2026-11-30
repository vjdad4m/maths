import CardinalityElevenThreeTree102Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK102_5_0 : ∀ q∈elevenThreeWires102_5_0, orbitChoiceFast elevenThreeShape102 elevenThreeFix102_5 52 q := by decide +kernel
private theorem elevenThreeOrbitOK102_5_1 : ∀ q∈elevenThreeWires102_5_1, orbitChoiceFast elevenThreeShape102 elevenThreeFix102_5 52 q := by decide +kernel
private theorem elevenThreeOrbitOK102_5_2 : ∀ q∈elevenThreeWires102_5_2, orbitChoiceFast elevenThreeShape102 elevenThreeFix102_5 52 q := by decide +kernel
private theorem elevenThreeOrbitOK102_5Suffix1 : ∀ q∈elevenThreeWires102_5Suffix1, orbitChoiceFast elevenThreeShape102 elevenThreeFix102_5 52 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape102 elevenThreeFix102_5 52 q) elevenThreeWires102_5_1 elevenThreeWires102_5_2 elevenThreeOrbitOK102_5_1 elevenThreeOrbitOK102_5_2
private theorem elevenThreeOrbitOK102_5Suffix0 : ∀ q∈elevenThreeWires102_5Suffix0, orbitChoiceFast elevenThreeShape102 elevenThreeFix102_5 52 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape102 elevenThreeFix102_5 52 q) elevenThreeWires102_5_0 elevenThreeWires102_5Suffix1 elevenThreeOrbitOK102_5_0 elevenThreeOrbitOK102_5Suffix1

theorem elevenThreeOrbitOK102_5 : ∀ q∈elevenThreeWires102_5, orbitChoiceValid elevenThreeShape102 elevenThreeFix102_5 52 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape102 elevenThreeFix102_5 52 q (by decide +kernel) (elevenThreeOrbitOK102_5Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
