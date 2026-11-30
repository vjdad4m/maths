import CardinalityElevenThreeTree110Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK110_4_0 : ∀ q∈elevenThreeWires110_4_0, orbitChoiceFast elevenThreeShape110 elevenThreeFix110_4 225 q := by decide +kernel
private theorem elevenThreeOrbitOK110_4_1 : ∀ q∈elevenThreeWires110_4_1, orbitChoiceFast elevenThreeShape110 elevenThreeFix110_4 225 q := by decide +kernel
private theorem elevenThreeOrbitOK110_4_2 : ∀ q∈elevenThreeWires110_4_2, orbitChoiceFast elevenThreeShape110 elevenThreeFix110_4 225 q := by decide +kernel
private theorem elevenThreeOrbitOK110_4Suffix1 : ∀ q∈elevenThreeWires110_4Suffix1, orbitChoiceFast elevenThreeShape110 elevenThreeFix110_4 225 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape110 elevenThreeFix110_4 225 q) elevenThreeWires110_4_1 elevenThreeWires110_4_2 elevenThreeOrbitOK110_4_1 elevenThreeOrbitOK110_4_2
private theorem elevenThreeOrbitOK110_4Suffix0 : ∀ q∈elevenThreeWires110_4Suffix0, orbitChoiceFast elevenThreeShape110 elevenThreeFix110_4 225 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape110 elevenThreeFix110_4 225 q) elevenThreeWires110_4_0 elevenThreeWires110_4Suffix1 elevenThreeOrbitOK110_4_0 elevenThreeOrbitOK110_4Suffix1

theorem elevenThreeOrbitOK110_4 : ∀ q∈elevenThreeWires110_4, orbitChoiceValid elevenThreeShape110 elevenThreeFix110_4 225 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape110 elevenThreeFix110_4 225 q (by decide +kernel) (elevenThreeOrbitOK110_4Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
