import CardinalityElevenThreeTree110Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK110_23_0 : ∀ q∈elevenThreeWires110_23_0, orbitChoiceFast elevenThreeShape110 elevenThreeFix110_23 416 q := by decide +kernel
private theorem elevenThreeOrbitOK110_23_1 : ∀ q∈elevenThreeWires110_23_1, orbitChoiceFast elevenThreeShape110 elevenThreeFix110_23 416 q := by decide +kernel
private theorem elevenThreeOrbitOK110_23Suffix0 : ∀ q∈elevenThreeWires110_23Suffix0, orbitChoiceFast elevenThreeShape110 elevenThreeFix110_23 416 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape110 elevenThreeFix110_23 416 q) elevenThreeWires110_23_0 elevenThreeWires110_23_1 elevenThreeOrbitOK110_23_0 elevenThreeOrbitOK110_23_1

theorem elevenThreeOrbitOK110_23 : ∀ q∈elevenThreeWires110_23, orbitChoiceValid elevenThreeShape110 elevenThreeFix110_23 416 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape110 elevenThreeFix110_23 416 q (by decide +kernel) (elevenThreeOrbitOK110_23Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
