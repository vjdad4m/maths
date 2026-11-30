import CardinalityElevenThreeTree110Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK110_18_0 : ∀ q∈elevenThreeWires110_18_0, orbitChoiceFast elevenThreeShape110 elevenThreeFix110_18 293 q := by decide +kernel
private theorem elevenThreeOrbitOK110_18_1 : ∀ q∈elevenThreeWires110_18_1, orbitChoiceFast elevenThreeShape110 elevenThreeFix110_18 293 q := by decide +kernel
private theorem elevenThreeOrbitOK110_18_2 : ∀ q∈elevenThreeWires110_18_2, orbitChoiceFast elevenThreeShape110 elevenThreeFix110_18 293 q := by decide +kernel
private theorem elevenThreeOrbitOK110_18Suffix1 : ∀ q∈elevenThreeWires110_18Suffix1, orbitChoiceFast elevenThreeShape110 elevenThreeFix110_18 293 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape110 elevenThreeFix110_18 293 q) elevenThreeWires110_18_1 elevenThreeWires110_18_2 elevenThreeOrbitOK110_18_1 elevenThreeOrbitOK110_18_2
private theorem elevenThreeOrbitOK110_18Suffix0 : ∀ q∈elevenThreeWires110_18Suffix0, orbitChoiceFast elevenThreeShape110 elevenThreeFix110_18 293 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape110 elevenThreeFix110_18 293 q) elevenThreeWires110_18_0 elevenThreeWires110_18Suffix1 elevenThreeOrbitOK110_18_0 elevenThreeOrbitOK110_18Suffix1

theorem elevenThreeOrbitOK110_18 : ∀ q∈elevenThreeWires110_18, orbitChoiceValid elevenThreeShape110 elevenThreeFix110_18 293 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape110 elevenThreeFix110_18 293 q (by decide +kernel) (elevenThreeOrbitOK110_18Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
