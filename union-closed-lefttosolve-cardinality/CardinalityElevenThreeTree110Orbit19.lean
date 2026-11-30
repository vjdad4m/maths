import CardinalityElevenThreeTree110Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK110_19_0 : ∀ q∈elevenThreeWires110_19_0, orbitChoiceFast elevenThreeShape110 elevenThreeFix110_19 805 q := by decide +kernel
private theorem elevenThreeOrbitOK110_19_1 : ∀ q∈elevenThreeWires110_19_1, orbitChoiceFast elevenThreeShape110 elevenThreeFix110_19 805 q := by decide +kernel
private theorem elevenThreeOrbitOK110_19_2 : ∀ q∈elevenThreeWires110_19_2, orbitChoiceFast elevenThreeShape110 elevenThreeFix110_19 805 q := by decide +kernel
private theorem elevenThreeOrbitOK110_19Suffix1 : ∀ q∈elevenThreeWires110_19Suffix1, orbitChoiceFast elevenThreeShape110 elevenThreeFix110_19 805 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape110 elevenThreeFix110_19 805 q) elevenThreeWires110_19_1 elevenThreeWires110_19_2 elevenThreeOrbitOK110_19_1 elevenThreeOrbitOK110_19_2
private theorem elevenThreeOrbitOK110_19Suffix0 : ∀ q∈elevenThreeWires110_19Suffix0, orbitChoiceFast elevenThreeShape110 elevenThreeFix110_19 805 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape110 elevenThreeFix110_19 805 q) elevenThreeWires110_19_0 elevenThreeWires110_19Suffix1 elevenThreeOrbitOK110_19_0 elevenThreeOrbitOK110_19Suffix1

theorem elevenThreeOrbitOK110_19 : ∀ q∈elevenThreeWires110_19, orbitChoiceValid elevenThreeShape110 elevenThreeFix110_19 805 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape110 elevenThreeFix110_19 805 q (by decide +kernel) (elevenThreeOrbitOK110_19Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
