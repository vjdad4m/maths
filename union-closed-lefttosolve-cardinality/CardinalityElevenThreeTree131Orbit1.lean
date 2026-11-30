import CardinalityElevenThreeTree131Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK131_1_0 : ∀ q∈elevenThreeWires131_1_0, orbitChoiceFast elevenThreeShape131 elevenThreeFix131_1 200 q := by decide +kernel
private theorem elevenThreeOrbitOK131_1_1 : ∀ q∈elevenThreeWires131_1_1, orbitChoiceFast elevenThreeShape131 elevenThreeFix131_1 200 q := by decide +kernel
private theorem elevenThreeOrbitOK131_1_2 : ∀ q∈elevenThreeWires131_1_2, orbitChoiceFast elevenThreeShape131 elevenThreeFix131_1 200 q := by decide +kernel
private theorem elevenThreeOrbitOK131_1Suffix1 : ∀ q∈elevenThreeWires131_1Suffix1, orbitChoiceFast elevenThreeShape131 elevenThreeFix131_1 200 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape131 elevenThreeFix131_1 200 q) elevenThreeWires131_1_1 elevenThreeWires131_1_2 elevenThreeOrbitOK131_1_1 elevenThreeOrbitOK131_1_2
private theorem elevenThreeOrbitOK131_1Suffix0 : ∀ q∈elevenThreeWires131_1Suffix0, orbitChoiceFast elevenThreeShape131 elevenThreeFix131_1 200 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape131 elevenThreeFix131_1 200 q) elevenThreeWires131_1_0 elevenThreeWires131_1Suffix1 elevenThreeOrbitOK131_1_0 elevenThreeOrbitOK131_1Suffix1

theorem elevenThreeOrbitOK131_1 : ∀ q∈elevenThreeWires131_1, orbitChoiceValid elevenThreeShape131 elevenThreeFix131_1 200 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape131 elevenThreeFix131_1 200 q (by decide +kernel) (elevenThreeOrbitOK131_1Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
