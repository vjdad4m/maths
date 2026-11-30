import CardinalityElevenThreeTree101Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK101_4_0 : ∀ q∈elevenThreeWires101_4_0, orbitChoiceFast elevenThreeShape101 elevenThreeFix101_4 1584 q := by decide +kernel
private theorem elevenThreeOrbitOK101_4_1 : ∀ q∈elevenThreeWires101_4_1, orbitChoiceFast elevenThreeShape101 elevenThreeFix101_4 1584 q := by decide +kernel
private theorem elevenThreeOrbitOK101_4Suffix0 : ∀ q∈elevenThreeWires101_4Suffix0, orbitChoiceFast elevenThreeShape101 elevenThreeFix101_4 1584 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape101 elevenThreeFix101_4 1584 q) elevenThreeWires101_4_0 elevenThreeWires101_4_1 elevenThreeOrbitOK101_4_0 elevenThreeOrbitOK101_4_1

theorem elevenThreeOrbitOK101_4 : ∀ q∈elevenThreeWires101_4, orbitChoiceValid elevenThreeShape101 elevenThreeFix101_4 1584 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape101 elevenThreeFix101_4 1584 q (by decide +kernel) (elevenThreeOrbitOK101_4Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
