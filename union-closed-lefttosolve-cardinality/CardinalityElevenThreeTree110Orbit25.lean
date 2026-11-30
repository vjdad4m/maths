import CardinalityElevenThreeTree110Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK110_25_0 : ∀ q∈elevenThreeWires110_25_0, orbitChoiceFast elevenThreeShape110 elevenThreeFix110_25 417 q := by decide +kernel
private theorem elevenThreeOrbitOK110_25_1 : ∀ q∈elevenThreeWires110_25_1, orbitChoiceFast elevenThreeShape110 elevenThreeFix110_25 417 q := by decide +kernel
private theorem elevenThreeOrbitOK110_25Suffix0 : ∀ q∈elevenThreeWires110_25Suffix0, orbitChoiceFast elevenThreeShape110 elevenThreeFix110_25 417 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape110 elevenThreeFix110_25 417 q) elevenThreeWires110_25_0 elevenThreeWires110_25_1 elevenThreeOrbitOK110_25_0 elevenThreeOrbitOK110_25_1

theorem elevenThreeOrbitOK110_25 : ∀ q∈elevenThreeWires110_25, orbitChoiceValid elevenThreeShape110 elevenThreeFix110_25 417 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape110 elevenThreeFix110_25 417 q (by decide +kernel) (elevenThreeOrbitOK110_25Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
