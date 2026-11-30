import CardinalityElevenThreeTree102Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK102_38_0 : ∀ q∈elevenThreeWires102_38_0, orbitChoiceFast elevenThreeShape102 elevenThreeFix102_38 145 q := by decide +kernel
private theorem elevenThreeOrbitOK102_38_1 : ∀ q∈elevenThreeWires102_38_1, orbitChoiceFast elevenThreeShape102 elevenThreeFix102_38 145 q := by decide +kernel
private theorem elevenThreeOrbitOK102_38Suffix0 : ∀ q∈elevenThreeWires102_38Suffix0, orbitChoiceFast elevenThreeShape102 elevenThreeFix102_38 145 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape102 elevenThreeFix102_38 145 q) elevenThreeWires102_38_0 elevenThreeWires102_38_1 elevenThreeOrbitOK102_38_0 elevenThreeOrbitOK102_38_1

theorem elevenThreeOrbitOK102_38 : ∀ q∈elevenThreeWires102_38, orbitChoiceValid elevenThreeShape102 elevenThreeFix102_38 145 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape102 elevenThreeFix102_38 145 q (by decide +kernel) (elevenThreeOrbitOK102_38Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
