import CardinalityElevenThreeTree110Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK110_5_0 : ∀ q∈elevenThreeWires110_5_0, orbitChoiceFast elevenThreeShape110 elevenThreeFix110_5 101 q := by decide +kernel
private theorem elevenThreeOrbitOK110_5_1 : ∀ q∈elevenThreeWires110_5_1, orbitChoiceFast elevenThreeShape110 elevenThreeFix110_5 101 q := by decide +kernel
private theorem elevenThreeOrbitOK110_5_2 : ∀ q∈elevenThreeWires110_5_2, orbitChoiceFast elevenThreeShape110 elevenThreeFix110_5 101 q := by decide +kernel
private theorem elevenThreeOrbitOK110_5_3 : ∀ q∈elevenThreeWires110_5_3, orbitChoiceFast elevenThreeShape110 elevenThreeFix110_5 101 q := by decide +kernel
private theorem elevenThreeOrbitOK110_5Suffix2 : ∀ q∈elevenThreeWires110_5Suffix2, orbitChoiceFast elevenThreeShape110 elevenThreeFix110_5 101 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape110 elevenThreeFix110_5 101 q) elevenThreeWires110_5_2 elevenThreeWires110_5_3 elevenThreeOrbitOK110_5_2 elevenThreeOrbitOK110_5_3
private theorem elevenThreeOrbitOK110_5Suffix1 : ∀ q∈elevenThreeWires110_5Suffix1, orbitChoiceFast elevenThreeShape110 elevenThreeFix110_5 101 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape110 elevenThreeFix110_5 101 q) elevenThreeWires110_5_1 elevenThreeWires110_5Suffix2 elevenThreeOrbitOK110_5_1 elevenThreeOrbitOK110_5Suffix2
private theorem elevenThreeOrbitOK110_5Suffix0 : ∀ q∈elevenThreeWires110_5Suffix0, orbitChoiceFast elevenThreeShape110 elevenThreeFix110_5 101 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape110 elevenThreeFix110_5 101 q) elevenThreeWires110_5_0 elevenThreeWires110_5Suffix1 elevenThreeOrbitOK110_5_0 elevenThreeOrbitOK110_5Suffix1

theorem elevenThreeOrbitOK110_5 : ∀ q∈elevenThreeWires110_5, orbitChoiceValid elevenThreeShape110 elevenThreeFix110_5 101 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape110 elevenThreeFix110_5 101 q (by decide +kernel) (elevenThreeOrbitOK110_5Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
