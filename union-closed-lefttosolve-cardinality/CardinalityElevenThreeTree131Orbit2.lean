import CardinalityElevenThreeTree131Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK131_2_0 : ∀ q∈elevenThreeWires131_2_0, orbitChoiceFast elevenThreeShape131 elevenThreeFix131_2 456 q := by decide +kernel
private theorem elevenThreeOrbitOK131_2_1 : ∀ q∈elevenThreeWires131_2_1, orbitChoiceFast elevenThreeShape131 elevenThreeFix131_2 456 q := by decide +kernel
private theorem elevenThreeOrbitOK131_2_2 : ∀ q∈elevenThreeWires131_2_2, orbitChoiceFast elevenThreeShape131 elevenThreeFix131_2 456 q := by decide +kernel
private theorem elevenThreeOrbitOK131_2Suffix1 : ∀ q∈elevenThreeWires131_2Suffix1, orbitChoiceFast elevenThreeShape131 elevenThreeFix131_2 456 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape131 elevenThreeFix131_2 456 q) elevenThreeWires131_2_1 elevenThreeWires131_2_2 elevenThreeOrbitOK131_2_1 elevenThreeOrbitOK131_2_2
private theorem elevenThreeOrbitOK131_2Suffix0 : ∀ q∈elevenThreeWires131_2Suffix0, orbitChoiceFast elevenThreeShape131 elevenThreeFix131_2 456 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape131 elevenThreeFix131_2 456 q) elevenThreeWires131_2_0 elevenThreeWires131_2Suffix1 elevenThreeOrbitOK131_2_0 elevenThreeOrbitOK131_2Suffix1

theorem elevenThreeOrbitOK131_2 : ∀ q∈elevenThreeWires131_2, orbitChoiceValid elevenThreeShape131 elevenThreeFix131_2 456 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape131 elevenThreeFix131_2 456 q (by decide +kernel) (elevenThreeOrbitOK131_2Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
