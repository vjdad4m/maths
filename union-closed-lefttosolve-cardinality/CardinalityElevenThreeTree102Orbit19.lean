import CardinalityElevenThreeTree102Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK102_19_0 : ∀ q∈elevenThreeWires102_19_0, orbitChoiceFast elevenThreeShape102 elevenThreeFix102_19 816 q := by decide +kernel
private theorem elevenThreeOrbitOK102_19_1 : ∀ q∈elevenThreeWires102_19_1, orbitChoiceFast elevenThreeShape102 elevenThreeFix102_19 816 q := by decide +kernel
private theorem elevenThreeOrbitOK102_19_2 : ∀ q∈elevenThreeWires102_19_2, orbitChoiceFast elevenThreeShape102 elevenThreeFix102_19 816 q := by decide +kernel
private theorem elevenThreeOrbitOK102_19Suffix1 : ∀ q∈elevenThreeWires102_19Suffix1, orbitChoiceFast elevenThreeShape102 elevenThreeFix102_19 816 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape102 elevenThreeFix102_19 816 q) elevenThreeWires102_19_1 elevenThreeWires102_19_2 elevenThreeOrbitOK102_19_1 elevenThreeOrbitOK102_19_2
private theorem elevenThreeOrbitOK102_19Suffix0 : ∀ q∈elevenThreeWires102_19Suffix0, orbitChoiceFast elevenThreeShape102 elevenThreeFix102_19 816 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape102 elevenThreeFix102_19 816 q) elevenThreeWires102_19_0 elevenThreeWires102_19Suffix1 elevenThreeOrbitOK102_19_0 elevenThreeOrbitOK102_19Suffix1

theorem elevenThreeOrbitOK102_19 : ∀ q∈elevenThreeWires102_19, orbitChoiceValid elevenThreeShape102 elevenThreeFix102_19 816 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape102 elevenThreeFix102_19 816 q (by decide +kernel) (elevenThreeOrbitOK102_19Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
