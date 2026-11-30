import CardinalityElevenThreeTree102Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK102_17_0 : ∀ q∈elevenThreeWires102_17_0, orbitChoiceFast elevenThreeShape102 elevenThreeFix102_17 817 q := by decide +kernel
private theorem elevenThreeOrbitOK102_17_1 : ∀ q∈elevenThreeWires102_17_1, orbitChoiceFast elevenThreeShape102 elevenThreeFix102_17 817 q := by decide +kernel
private theorem elevenThreeOrbitOK102_17_2 : ∀ q∈elevenThreeWires102_17_2, orbitChoiceFast elevenThreeShape102 elevenThreeFix102_17 817 q := by decide +kernel
private theorem elevenThreeOrbitOK102_17Suffix1 : ∀ q∈elevenThreeWires102_17Suffix1, orbitChoiceFast elevenThreeShape102 elevenThreeFix102_17 817 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape102 elevenThreeFix102_17 817 q) elevenThreeWires102_17_1 elevenThreeWires102_17_2 elevenThreeOrbitOK102_17_1 elevenThreeOrbitOK102_17_2
private theorem elevenThreeOrbitOK102_17Suffix0 : ∀ q∈elevenThreeWires102_17Suffix0, orbitChoiceFast elevenThreeShape102 elevenThreeFix102_17 817 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape102 elevenThreeFix102_17 817 q) elevenThreeWires102_17_0 elevenThreeWires102_17Suffix1 elevenThreeOrbitOK102_17_0 elevenThreeOrbitOK102_17Suffix1

theorem elevenThreeOrbitOK102_17 : ∀ q∈elevenThreeWires102_17, orbitChoiceValid elevenThreeShape102 elevenThreeFix102_17 817 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape102 elevenThreeFix102_17 817 q (by decide +kernel) (elevenThreeOrbitOK102_17Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
