import CardinalityElevenThreeTree110Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK110_3_0 : ∀ q∈elevenThreeWires110_3_0, orbitChoiceFast elevenThreeShape110 elevenThreeFix110_3 228 q := by decide +kernel
private theorem elevenThreeOrbitOK110_3_1 : ∀ q∈elevenThreeWires110_3_1, orbitChoiceFast elevenThreeShape110 elevenThreeFix110_3 228 q := by decide +kernel
private theorem elevenThreeOrbitOK110_3_2 : ∀ q∈elevenThreeWires110_3_2, orbitChoiceFast elevenThreeShape110 elevenThreeFix110_3 228 q := by decide +kernel
private theorem elevenThreeOrbitOK110_3_3 : ∀ q∈elevenThreeWires110_3_3, orbitChoiceFast elevenThreeShape110 elevenThreeFix110_3 228 q := by decide +kernel
private theorem elevenThreeOrbitOK110_3_4 : ∀ q∈elevenThreeWires110_3_4, orbitChoiceFast elevenThreeShape110 elevenThreeFix110_3 228 q := by decide +kernel
private theorem elevenThreeOrbitOK110_3Suffix3 : ∀ q∈elevenThreeWires110_3Suffix3, orbitChoiceFast elevenThreeShape110 elevenThreeFix110_3 228 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape110 elevenThreeFix110_3 228 q) elevenThreeWires110_3_3 elevenThreeWires110_3_4 elevenThreeOrbitOK110_3_3 elevenThreeOrbitOK110_3_4
private theorem elevenThreeOrbitOK110_3Suffix2 : ∀ q∈elevenThreeWires110_3Suffix2, orbitChoiceFast elevenThreeShape110 elevenThreeFix110_3 228 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape110 elevenThreeFix110_3 228 q) elevenThreeWires110_3_2 elevenThreeWires110_3Suffix3 elevenThreeOrbitOK110_3_2 elevenThreeOrbitOK110_3Suffix3
private theorem elevenThreeOrbitOK110_3Suffix1 : ∀ q∈elevenThreeWires110_3Suffix1, orbitChoiceFast elevenThreeShape110 elevenThreeFix110_3 228 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape110 elevenThreeFix110_3 228 q) elevenThreeWires110_3_1 elevenThreeWires110_3Suffix2 elevenThreeOrbitOK110_3_1 elevenThreeOrbitOK110_3Suffix2
private theorem elevenThreeOrbitOK110_3Suffix0 : ∀ q∈elevenThreeWires110_3Suffix0, orbitChoiceFast elevenThreeShape110 elevenThreeFix110_3 228 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape110 elevenThreeFix110_3 228 q) elevenThreeWires110_3_0 elevenThreeWires110_3Suffix1 elevenThreeOrbitOK110_3_0 elevenThreeOrbitOK110_3Suffix1

theorem elevenThreeOrbitOK110_3 : ∀ q∈elevenThreeWires110_3, orbitChoiceValid elevenThreeShape110 elevenThreeFix110_3 228 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape110 elevenThreeFix110_3 228 q (by decide +kernel) (elevenThreeOrbitOK110_3Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
