import CardinalityElevenThreeTree101Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK101_5_0 : ∀ q∈elevenThreeWires101_5_0, orbitChoiceFast elevenThreeShape101 elevenThreeFix101_5 113 q := by decide +kernel
private theorem elevenThreeOrbitOK101_5_1 : ∀ q∈elevenThreeWires101_5_1, orbitChoiceFast elevenThreeShape101 elevenThreeFix101_5 113 q := by decide +kernel
private theorem elevenThreeOrbitOK101_5Suffix0 : ∀ q∈elevenThreeWires101_5Suffix0, orbitChoiceFast elevenThreeShape101 elevenThreeFix101_5 113 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape101 elevenThreeFix101_5 113 q) elevenThreeWires101_5_0 elevenThreeWires101_5_1 elevenThreeOrbitOK101_5_0 elevenThreeOrbitOK101_5_1

theorem elevenThreeOrbitOK101_5 : ∀ q∈elevenThreeWires101_5, orbitChoiceValid elevenThreeShape101 elevenThreeFix101_5 113 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape101 elevenThreeFix101_5 113 q (by decide +kernel) (elevenThreeOrbitOK101_5Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
