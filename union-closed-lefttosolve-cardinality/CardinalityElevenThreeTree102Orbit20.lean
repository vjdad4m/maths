import CardinalityElevenThreeTree102Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK102_20_0 : ∀ q∈elevenThreeWires102_20_0, orbitChoiceFast elevenThreeShape102 elevenThreeFix102_20 308 q := by decide +kernel
private theorem elevenThreeOrbitOK102_20_1 : ∀ q∈elevenThreeWires102_20_1, orbitChoiceFast elevenThreeShape102 elevenThreeFix102_20 308 q := by decide +kernel
private theorem elevenThreeOrbitOK102_20_2 : ∀ q∈elevenThreeWires102_20_2, orbitChoiceFast elevenThreeShape102 elevenThreeFix102_20 308 q := by decide +kernel
private theorem elevenThreeOrbitOK102_20Suffix1 : ∀ q∈elevenThreeWires102_20Suffix1, orbitChoiceFast elevenThreeShape102 elevenThreeFix102_20 308 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape102 elevenThreeFix102_20 308 q) elevenThreeWires102_20_1 elevenThreeWires102_20_2 elevenThreeOrbitOK102_20_1 elevenThreeOrbitOK102_20_2
private theorem elevenThreeOrbitOK102_20Suffix0 : ∀ q∈elevenThreeWires102_20Suffix0, orbitChoiceFast elevenThreeShape102 elevenThreeFix102_20 308 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape102 elevenThreeFix102_20 308 q) elevenThreeWires102_20_0 elevenThreeWires102_20Suffix1 elevenThreeOrbitOK102_20_0 elevenThreeOrbitOK102_20Suffix1

theorem elevenThreeOrbitOK102_20 : ∀ q∈elevenThreeWires102_20, orbitChoiceValid elevenThreeShape102 elevenThreeFix102_20 308 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape102 elevenThreeFix102_20 308 q (by decide +kernel) (elevenThreeOrbitOK102_20Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
