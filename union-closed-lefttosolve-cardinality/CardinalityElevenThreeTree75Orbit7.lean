import CardinalityElevenThreeTree75Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK75_7_0 : ∀ q∈elevenThreeWires75_7_0, orbitChoiceFast elevenThreeShape75 elevenThreeFix75_7 1592 q := by decide +kernel
private theorem elevenThreeOrbitOK75_7_1 : ∀ q∈elevenThreeWires75_7_1, orbitChoiceFast elevenThreeShape75 elevenThreeFix75_7 1592 q := by decide +kernel
private theorem elevenThreeOrbitOK75_7_2 : ∀ q∈elevenThreeWires75_7_2, orbitChoiceFast elevenThreeShape75 elevenThreeFix75_7 1592 q := by decide +kernel
private theorem elevenThreeOrbitOK75_7Suffix1 : ∀ q∈elevenThreeWires75_7Suffix1, orbitChoiceFast elevenThreeShape75 elevenThreeFix75_7 1592 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape75 elevenThreeFix75_7 1592 q) elevenThreeWires75_7_1 elevenThreeWires75_7_2 elevenThreeOrbitOK75_7_1 elevenThreeOrbitOK75_7_2
private theorem elevenThreeOrbitOK75_7Suffix0 : ∀ q∈elevenThreeWires75_7Suffix0, orbitChoiceFast elevenThreeShape75 elevenThreeFix75_7 1592 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape75 elevenThreeFix75_7 1592 q) elevenThreeWires75_7_0 elevenThreeWires75_7Suffix1 elevenThreeOrbitOK75_7_0 elevenThreeOrbitOK75_7Suffix1

theorem elevenThreeOrbitOK75_7 : ∀ q∈elevenThreeWires75_7, orbitChoiceValid elevenThreeShape75 elevenThreeFix75_7 1592 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape75 elevenThreeFix75_7 1592 q (by decide +kernel) (elevenThreeOrbitOK75_7Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
