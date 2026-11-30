import CardinalityElevenThreeTree110Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK110_2_0 : ∀ q∈elevenThreeWires110_2_0, orbitChoiceFast elevenThreeShape110 elevenThreeFix110_2 224 q := by decide +kernel
private theorem elevenThreeOrbitOK110_2_1 : ∀ q∈elevenThreeWires110_2_1, orbitChoiceFast elevenThreeShape110 elevenThreeFix110_2 224 q := by decide +kernel
private theorem elevenThreeOrbitOK110_2_2 : ∀ q∈elevenThreeWires110_2_2, orbitChoiceFast elevenThreeShape110 elevenThreeFix110_2 224 q := by decide +kernel
private theorem elevenThreeOrbitOK110_2Suffix1 : ∀ q∈elevenThreeWires110_2Suffix1, orbitChoiceFast elevenThreeShape110 elevenThreeFix110_2 224 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape110 elevenThreeFix110_2 224 q) elevenThreeWires110_2_1 elevenThreeWires110_2_2 elevenThreeOrbitOK110_2_1 elevenThreeOrbitOK110_2_2
private theorem elevenThreeOrbitOK110_2Suffix0 : ∀ q∈elevenThreeWires110_2Suffix0, orbitChoiceFast elevenThreeShape110 elevenThreeFix110_2 224 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape110 elevenThreeFix110_2 224 q) elevenThreeWires110_2_0 elevenThreeWires110_2Suffix1 elevenThreeOrbitOK110_2_0 elevenThreeOrbitOK110_2Suffix1

theorem elevenThreeOrbitOK110_2 : ∀ q∈elevenThreeWires110_2, orbitChoiceValid elevenThreeShape110 elevenThreeFix110_2 224 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape110 elevenThreeFix110_2 224 q (by decide +kernel) (elevenThreeOrbitOK110_2Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
