import CardinalityElevenThreeTree101Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK101_6_0 : ∀ q∈elevenThreeWires101_6_0, orbitChoiceFast elevenThreeShape101 elevenThreeFix101_6 54 q := by decide +kernel
private theorem elevenThreeOrbitOK101_6_1 : ∀ q∈elevenThreeWires101_6_1, orbitChoiceFast elevenThreeShape101 elevenThreeFix101_6 54 q := by decide +kernel
private theorem elevenThreeOrbitOK101_6Suffix0 : ∀ q∈elevenThreeWires101_6Suffix0, orbitChoiceFast elevenThreeShape101 elevenThreeFix101_6 54 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape101 elevenThreeFix101_6 54 q) elevenThreeWires101_6_0 elevenThreeWires101_6_1 elevenThreeOrbitOK101_6_0 elevenThreeOrbitOK101_6_1

theorem elevenThreeOrbitOK101_6 : ∀ q∈elevenThreeWires101_6, orbitChoiceValid elevenThreeShape101 elevenThreeFix101_6 54 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape101 elevenThreeFix101_6 54 q (by decide +kernel) (elevenThreeOrbitOK101_6Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
