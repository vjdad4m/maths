import CardinalityElevenThreeTree101Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK101_3_0 : ∀ q∈elevenThreeWires101_3_0, orbitChoiceFast elevenThreeShape101 elevenThreeFix101_3 52 q := by decide +kernel
private theorem elevenThreeOrbitOK101_3_1 : ∀ q∈elevenThreeWires101_3_1, orbitChoiceFast elevenThreeShape101 elevenThreeFix101_3 52 q := by decide +kernel
private theorem elevenThreeOrbitOK101_3Suffix0 : ∀ q∈elevenThreeWires101_3Suffix0, orbitChoiceFast elevenThreeShape101 elevenThreeFix101_3 52 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape101 elevenThreeFix101_3 52 q) elevenThreeWires101_3_0 elevenThreeWires101_3_1 elevenThreeOrbitOK101_3_0 elevenThreeOrbitOK101_3_1

theorem elevenThreeOrbitOK101_3 : ∀ q∈elevenThreeWires101_3, orbitChoiceValid elevenThreeShape101 elevenThreeFix101_3 52 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape101 elevenThreeFix101_3 52 q (by decide +kernel) (elevenThreeOrbitOK101_3Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
