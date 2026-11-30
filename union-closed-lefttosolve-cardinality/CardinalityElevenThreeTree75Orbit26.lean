import CardinalityElevenThreeTree75Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK75_26_0 : ∀ q∈elevenThreeWires75_26_0, orbitChoiceFast elevenThreeShape75 elevenThreeFix75_26 1608 q := by decide +kernel
private theorem elevenThreeOrbitOK75_26_1 : ∀ q∈elevenThreeWires75_26_1, orbitChoiceFast elevenThreeShape75 elevenThreeFix75_26 1608 q := by decide +kernel
private theorem elevenThreeOrbitOK75_26Suffix0 : ∀ q∈elevenThreeWires75_26Suffix0, orbitChoiceFast elevenThreeShape75 elevenThreeFix75_26 1608 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape75 elevenThreeFix75_26 1608 q) elevenThreeWires75_26_0 elevenThreeWires75_26_1 elevenThreeOrbitOK75_26_0 elevenThreeOrbitOK75_26_1

theorem elevenThreeOrbitOK75_26 : ∀ q∈elevenThreeWires75_26, orbitChoiceValid elevenThreeShape75 elevenThreeFix75_26 1608 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape75 elevenThreeFix75_26 1608 q (by decide +kernel) (elevenThreeOrbitOK75_26Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
