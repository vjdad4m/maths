import CardinalityElevenThreeTree101Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK101_1_0 : ∀ q∈elevenThreeWires101_1_0, orbitChoiceFast elevenThreeShape101 elevenThreeFix101_1 112 q := by decide +kernel
private theorem elevenThreeOrbitOK101_1_1 : ∀ q∈elevenThreeWires101_1_1, orbitChoiceFast elevenThreeShape101 elevenThreeFix101_1 112 q := by decide +kernel
private theorem elevenThreeOrbitOK101_1Suffix0 : ∀ q∈elevenThreeWires101_1Suffix0, orbitChoiceFast elevenThreeShape101 elevenThreeFix101_1 112 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape101 elevenThreeFix101_1 112 q) elevenThreeWires101_1_0 elevenThreeWires101_1_1 elevenThreeOrbitOK101_1_0 elevenThreeOrbitOK101_1_1

theorem elevenThreeOrbitOK101_1 : ∀ q∈elevenThreeWires101_1, orbitChoiceValid elevenThreeShape101 elevenThreeFix101_1 112 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape101 elevenThreeFix101_1 112 q (by decide +kernel) (elevenThreeOrbitOK101_1Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
