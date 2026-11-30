import CardinalityElevenThreeTree110Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK110_1_0 : ∀ q∈elevenThreeWires110_1_0, orbitChoiceFast elevenThreeShape110 elevenThreeFix110_1 100 q := by decide +kernel
private theorem elevenThreeOrbitOK110_1_1 : ∀ q∈elevenThreeWires110_1_1, orbitChoiceFast elevenThreeShape110 elevenThreeFix110_1 100 q := by decide +kernel
private theorem elevenThreeOrbitOK110_1_2 : ∀ q∈elevenThreeWires110_1_2, orbitChoiceFast elevenThreeShape110 elevenThreeFix110_1 100 q := by decide +kernel
private theorem elevenThreeOrbitOK110_1_3 : ∀ q∈elevenThreeWires110_1_3, orbitChoiceFast elevenThreeShape110 elevenThreeFix110_1 100 q := by decide +kernel
private theorem elevenThreeOrbitOK110_1Suffix2 : ∀ q∈elevenThreeWires110_1Suffix2, orbitChoiceFast elevenThreeShape110 elevenThreeFix110_1 100 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape110 elevenThreeFix110_1 100 q) elevenThreeWires110_1_2 elevenThreeWires110_1_3 elevenThreeOrbitOK110_1_2 elevenThreeOrbitOK110_1_3
private theorem elevenThreeOrbitOK110_1Suffix1 : ∀ q∈elevenThreeWires110_1Suffix1, orbitChoiceFast elevenThreeShape110 elevenThreeFix110_1 100 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape110 elevenThreeFix110_1 100 q) elevenThreeWires110_1_1 elevenThreeWires110_1Suffix2 elevenThreeOrbitOK110_1_1 elevenThreeOrbitOK110_1Suffix2
private theorem elevenThreeOrbitOK110_1Suffix0 : ∀ q∈elevenThreeWires110_1Suffix0, orbitChoiceFast elevenThreeShape110 elevenThreeFix110_1 100 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape110 elevenThreeFix110_1 100 q) elevenThreeWires110_1_0 elevenThreeWires110_1Suffix1 elevenThreeOrbitOK110_1_0 elevenThreeOrbitOK110_1Suffix1

theorem elevenThreeOrbitOK110_1 : ∀ q∈elevenThreeWires110_1, orbitChoiceValid elevenThreeShape110 elevenThreeFix110_1 100 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape110 elevenThreeFix110_1 100 q (by decide +kernel) (elevenThreeOrbitOK110_1Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
