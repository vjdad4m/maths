import CardinalityElevenThreeTree131Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK131_3_0 : ∀ q∈elevenThreeWires131_3_0, orbitChoiceFast elevenThreeShape131 elevenThreeFix131_3 448 q := by decide +kernel
private theorem elevenThreeOrbitOK131_3_1 : ∀ q∈elevenThreeWires131_3_1, orbitChoiceFast elevenThreeShape131 elevenThreeFix131_3 448 q := by decide +kernel
private theorem elevenThreeOrbitOK131_3Suffix0 : ∀ q∈elevenThreeWires131_3Suffix0, orbitChoiceFast elevenThreeShape131 elevenThreeFix131_3 448 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape131 elevenThreeFix131_3 448 q) elevenThreeWires131_3_0 elevenThreeWires131_3_1 elevenThreeOrbitOK131_3_0 elevenThreeOrbitOK131_3_1

theorem elevenThreeOrbitOK131_3 : ∀ q∈elevenThreeWires131_3, orbitChoiceValid elevenThreeShape131 elevenThreeFix131_3 448 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape131 elevenThreeFix131_3 448 q (by decide +kernel) (elevenThreeOrbitOK131_3Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
