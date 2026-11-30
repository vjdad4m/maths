import CardinalityElevenThreeTree102Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK102_10_0 : ∀ q∈elevenThreeWires102_10_0, orbitChoiceFast elevenThreeShape102 elevenThreeFix102_10 817 q := by decide +kernel
private theorem elevenThreeOrbitOK102_10_1 : ∀ q∈elevenThreeWires102_10_1, orbitChoiceFast elevenThreeShape102 elevenThreeFix102_10 817 q := by decide +kernel
private theorem elevenThreeOrbitOK102_10_2 : ∀ q∈elevenThreeWires102_10_2, orbitChoiceFast elevenThreeShape102 elevenThreeFix102_10 817 q := by decide +kernel
private theorem elevenThreeOrbitOK102_10Suffix1 : ∀ q∈elevenThreeWires102_10Suffix1, orbitChoiceFast elevenThreeShape102 elevenThreeFix102_10 817 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape102 elevenThreeFix102_10 817 q) elevenThreeWires102_10_1 elevenThreeWires102_10_2 elevenThreeOrbitOK102_10_1 elevenThreeOrbitOK102_10_2
private theorem elevenThreeOrbitOK102_10Suffix0 : ∀ q∈elevenThreeWires102_10Suffix0, orbitChoiceFast elevenThreeShape102 elevenThreeFix102_10 817 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape102 elevenThreeFix102_10 817 q) elevenThreeWires102_10_0 elevenThreeWires102_10Suffix1 elevenThreeOrbitOK102_10_0 elevenThreeOrbitOK102_10Suffix1

theorem elevenThreeOrbitOK102_10 : ∀ q∈elevenThreeWires102_10, orbitChoiceValid elevenThreeShape102 elevenThreeFix102_10 817 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape102 elevenThreeFix102_10 817 q (by decide +kernel) (elevenThreeOrbitOK102_10Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
