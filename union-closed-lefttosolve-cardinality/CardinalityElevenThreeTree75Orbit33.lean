import CardinalityElevenThreeTree75Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK75_33_0 : ∀ q∈elevenThreeWires75_33_0, orbitChoiceFast elevenThreeShape75 elevenThreeFix75_33 90 q := by decide +kernel
private theorem elevenThreeOrbitOK75_33_1 : ∀ q∈elevenThreeWires75_33_1, orbitChoiceFast elevenThreeShape75 elevenThreeFix75_33 90 q := by decide +kernel
private theorem elevenThreeOrbitOK75_33Suffix0 : ∀ q∈elevenThreeWires75_33Suffix0, orbitChoiceFast elevenThreeShape75 elevenThreeFix75_33 90 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape75 elevenThreeFix75_33 90 q) elevenThreeWires75_33_0 elevenThreeWires75_33_1 elevenThreeOrbitOK75_33_0 elevenThreeOrbitOK75_33_1

theorem elevenThreeOrbitOK75_33 : ∀ q∈elevenThreeWires75_33, orbitChoiceValid elevenThreeShape75 elevenThreeFix75_33 90 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape75 elevenThreeFix75_33 90 q (by decide +kernel) (elevenThreeOrbitOK75_33Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
