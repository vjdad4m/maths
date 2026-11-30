import CardinalityElevenThreeTree110Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK110_14_0 : ∀ q∈elevenThreeWires110_14_0, orbitChoiceFast elevenThreeShape110 elevenThreeFix110_14 864 q := by decide +kernel
private theorem elevenThreeOrbitOK110_14_1 : ∀ q∈elevenThreeWires110_14_1, orbitChoiceFast elevenThreeShape110 elevenThreeFix110_14 864 q := by decide +kernel
private theorem elevenThreeOrbitOK110_14Suffix0 : ∀ q∈elevenThreeWires110_14Suffix0, orbitChoiceFast elevenThreeShape110 elevenThreeFix110_14 864 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape110 elevenThreeFix110_14 864 q) elevenThreeWires110_14_0 elevenThreeWires110_14_1 elevenThreeOrbitOK110_14_0 elevenThreeOrbitOK110_14_1

theorem elevenThreeOrbitOK110_14 : ∀ q∈elevenThreeWires110_14, orbitChoiceValid elevenThreeShape110 elevenThreeFix110_14 864 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape110 elevenThreeFix110_14 864 q (by decide +kernel) (elevenThreeOrbitOK110_14Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
