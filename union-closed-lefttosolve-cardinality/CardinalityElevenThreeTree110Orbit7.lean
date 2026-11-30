import CardinalityElevenThreeTree110Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK110_7_0 : ∀ q∈elevenThreeWires110_7_0, orbitChoiceFast elevenThreeShape110 elevenThreeFix110_7 480 q := by decide +kernel
private theorem elevenThreeOrbitOK110_7_1 : ∀ q∈elevenThreeWires110_7_1, orbitChoiceFast elevenThreeShape110 elevenThreeFix110_7 480 q := by decide +kernel
private theorem elevenThreeOrbitOK110_7Suffix0 : ∀ q∈elevenThreeWires110_7Suffix0, orbitChoiceFast elevenThreeShape110 elevenThreeFix110_7 480 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape110 elevenThreeFix110_7 480 q) elevenThreeWires110_7_0 elevenThreeWires110_7_1 elevenThreeOrbitOK110_7_0 elevenThreeOrbitOK110_7_1

theorem elevenThreeOrbitOK110_7 : ∀ q∈elevenThreeWires110_7, orbitChoiceValid elevenThreeShape110 elevenThreeFix110_7 480 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape110 elevenThreeFix110_7 480 q (by decide +kernel) (elevenThreeOrbitOK110_7Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
