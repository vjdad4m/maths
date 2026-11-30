import CardinalityElevenThreeTree131Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK131_4_0 : ∀ q∈elevenThreeWires131_4_0, orbitChoiceFast elevenThreeShape131 elevenThreeFix131_4 194 q := by decide +kernel
private theorem elevenThreeOrbitOK131_4_1 : ∀ q∈elevenThreeWires131_4_1, orbitChoiceFast elevenThreeShape131 elevenThreeFix131_4 194 q := by decide +kernel
private theorem elevenThreeOrbitOK131_4Suffix0 : ∀ q∈elevenThreeWires131_4Suffix0, orbitChoiceFast elevenThreeShape131 elevenThreeFix131_4 194 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape131 elevenThreeFix131_4 194 q) elevenThreeWires131_4_0 elevenThreeWires131_4_1 elevenThreeOrbitOK131_4_0 elevenThreeOrbitOK131_4_1

theorem elevenThreeOrbitOK131_4 : ∀ q∈elevenThreeWires131_4, orbitChoiceValid elevenThreeShape131 elevenThreeFix131_4 194 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape131 elevenThreeFix131_4 194 q (by decide +kernel) (elevenThreeOrbitOK131_4Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
