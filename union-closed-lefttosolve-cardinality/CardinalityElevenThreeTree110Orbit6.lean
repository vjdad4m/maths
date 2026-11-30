import CardinalityElevenThreeTree110Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK110_6_0 : ∀ q∈elevenThreeWires110_6_0, orbitChoiceFast elevenThreeShape110 elevenThreeFix110_6 97 q := by decide +kernel
private theorem elevenThreeOrbitOK110_6_1 : ∀ q∈elevenThreeWires110_6_1, orbitChoiceFast elevenThreeShape110 elevenThreeFix110_6 97 q := by decide +kernel
private theorem elevenThreeOrbitOK110_6Suffix0 : ∀ q∈elevenThreeWires110_6Suffix0, orbitChoiceFast elevenThreeShape110 elevenThreeFix110_6 97 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape110 elevenThreeFix110_6 97 q) elevenThreeWires110_6_0 elevenThreeWires110_6_1 elevenThreeOrbitOK110_6_0 elevenThreeOrbitOK110_6_1

theorem elevenThreeOrbitOK110_6 : ∀ q∈elevenThreeWires110_6, orbitChoiceValid elevenThreeShape110 elevenThreeFix110_6 97 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape110 elevenThreeFix110_6 97 q (by decide +kernel) (elevenThreeOrbitOK110_6Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
