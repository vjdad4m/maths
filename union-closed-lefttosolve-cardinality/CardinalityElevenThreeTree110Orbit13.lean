import CardinalityElevenThreeTree110Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK110_13_0 : ∀ q∈elevenThreeWires110_13_0, orbitChoiceFast elevenThreeShape110 elevenThreeFix110_13 289 q := by decide +kernel
private theorem elevenThreeOrbitOK110_13_1 : ∀ q∈elevenThreeWires110_13_1, orbitChoiceFast elevenThreeShape110 elevenThreeFix110_13 289 q := by decide +kernel
private theorem elevenThreeOrbitOK110_13Suffix0 : ∀ q∈elevenThreeWires110_13Suffix0, orbitChoiceFast elevenThreeShape110 elevenThreeFix110_13 289 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape110 elevenThreeFix110_13 289 q) elevenThreeWires110_13_0 elevenThreeWires110_13_1 elevenThreeOrbitOK110_13_0 elevenThreeOrbitOK110_13_1

theorem elevenThreeOrbitOK110_13 : ∀ q∈elevenThreeWires110_13, orbitChoiceValid elevenThreeShape110 elevenThreeFix110_13 289 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape110 elevenThreeFix110_13 289 q (by decide +kernel) (elevenThreeOrbitOK110_13Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
