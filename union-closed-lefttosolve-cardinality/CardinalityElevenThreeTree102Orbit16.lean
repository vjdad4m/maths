import CardinalityElevenThreeTree102Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK102_16_0 : ∀ q∈elevenThreeWires102_16_0, orbitChoiceFast elevenThreeShape102 elevenThreeFix102_16 305 q := by decide +kernel
private theorem elevenThreeOrbitOK102_16_1 : ∀ q∈elevenThreeWires102_16_1, orbitChoiceFast elevenThreeShape102 elevenThreeFix102_16 305 q := by decide +kernel
private theorem elevenThreeOrbitOK102_16_2 : ∀ q∈elevenThreeWires102_16_2, orbitChoiceFast elevenThreeShape102 elevenThreeFix102_16 305 q := by decide +kernel
private theorem elevenThreeOrbitOK102_16Suffix1 : ∀ q∈elevenThreeWires102_16Suffix1, orbitChoiceFast elevenThreeShape102 elevenThreeFix102_16 305 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape102 elevenThreeFix102_16 305 q) elevenThreeWires102_16_1 elevenThreeWires102_16_2 elevenThreeOrbitOK102_16_1 elevenThreeOrbitOK102_16_2
private theorem elevenThreeOrbitOK102_16Suffix0 : ∀ q∈elevenThreeWires102_16Suffix0, orbitChoiceFast elevenThreeShape102 elevenThreeFix102_16 305 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape102 elevenThreeFix102_16 305 q) elevenThreeWires102_16_0 elevenThreeWires102_16Suffix1 elevenThreeOrbitOK102_16_0 elevenThreeOrbitOK102_16Suffix1

theorem elevenThreeOrbitOK102_16 : ∀ q∈elevenThreeWires102_16, orbitChoiceValid elevenThreeShape102 elevenThreeFix102_16 305 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape102 elevenThreeFix102_16 305 q (by decide +kernel) (elevenThreeOrbitOK102_16Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
