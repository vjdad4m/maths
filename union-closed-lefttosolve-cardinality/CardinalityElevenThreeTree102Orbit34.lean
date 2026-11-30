import CardinalityElevenThreeTree102Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK102_34_0 : ∀ q∈elevenThreeWires102_34_0, orbitChoiceFast elevenThreeShape102 elevenThreeFix102_34 401 q := by decide +kernel
private theorem elevenThreeOrbitOK102_34_1 : ∀ q∈elevenThreeWires102_34_1, orbitChoiceFast elevenThreeShape102 elevenThreeFix102_34 401 q := by decide +kernel
private theorem elevenThreeOrbitOK102_34_2 : ∀ q∈elevenThreeWires102_34_2, orbitChoiceFast elevenThreeShape102 elevenThreeFix102_34 401 q := by decide +kernel
private theorem elevenThreeOrbitOK102_34Suffix1 : ∀ q∈elevenThreeWires102_34Suffix1, orbitChoiceFast elevenThreeShape102 elevenThreeFix102_34 401 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape102 elevenThreeFix102_34 401 q) elevenThreeWires102_34_1 elevenThreeWires102_34_2 elevenThreeOrbitOK102_34_1 elevenThreeOrbitOK102_34_2
private theorem elevenThreeOrbitOK102_34Suffix0 : ∀ q∈elevenThreeWires102_34Suffix0, orbitChoiceFast elevenThreeShape102 elevenThreeFix102_34 401 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape102 elevenThreeFix102_34 401 q) elevenThreeWires102_34_0 elevenThreeWires102_34Suffix1 elevenThreeOrbitOK102_34_0 elevenThreeOrbitOK102_34Suffix1

theorem elevenThreeOrbitOK102_34 : ∀ q∈elevenThreeWires102_34, orbitChoiceValid elevenThreeShape102 elevenThreeFix102_34 401 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape102 elevenThreeFix102_34 401 q (by decide +kernel) (elevenThreeOrbitOK102_34Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
