import CardinalityElevenThreeTree102Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK102_18_0 : ∀ q∈elevenThreeWires102_18_0, orbitChoiceFast elevenThreeShape102 elevenThreeFix102_18 273 q := by decide +kernel
private theorem elevenThreeOrbitOK102_18_1 : ∀ q∈elevenThreeWires102_18_1, orbitChoiceFast elevenThreeShape102 elevenThreeFix102_18 273 q := by decide +kernel
private theorem elevenThreeOrbitOK102_18Suffix0 : ∀ q∈elevenThreeWires102_18Suffix0, orbitChoiceFast elevenThreeShape102 elevenThreeFix102_18 273 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape102 elevenThreeFix102_18 273 q) elevenThreeWires102_18_0 elevenThreeWires102_18_1 elevenThreeOrbitOK102_18_0 elevenThreeOrbitOK102_18_1

theorem elevenThreeOrbitOK102_18 : ∀ q∈elevenThreeWires102_18, orbitChoiceValid elevenThreeShape102 elevenThreeFix102_18 273 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape102 elevenThreeFix102_18 273 q (by decide +kernel) (elevenThreeOrbitOK102_18Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
