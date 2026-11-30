import CardinalityElevenThreeTree75Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK75_2_0 : ∀ q∈elevenThreeWires75_2_0, orbitChoiceFast elevenThreeShape75 elevenThreeFix75_2 25 q := by decide +kernel
private theorem elevenThreeOrbitOK75_2_1 : ∀ q∈elevenThreeWires75_2_1, orbitChoiceFast elevenThreeShape75 elevenThreeFix75_2 25 q := by decide +kernel
private theorem elevenThreeOrbitOK75_2_2 : ∀ q∈elevenThreeWires75_2_2, orbitChoiceFast elevenThreeShape75 elevenThreeFix75_2 25 q := by decide +kernel
private theorem elevenThreeOrbitOK75_2_3 : ∀ q∈elevenThreeWires75_2_3, orbitChoiceFast elevenThreeShape75 elevenThreeFix75_2 25 q := by decide +kernel
private theorem elevenThreeOrbitOK75_2Suffix2 : ∀ q∈elevenThreeWires75_2Suffix2, orbitChoiceFast elevenThreeShape75 elevenThreeFix75_2 25 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape75 elevenThreeFix75_2 25 q) elevenThreeWires75_2_2 elevenThreeWires75_2_3 elevenThreeOrbitOK75_2_2 elevenThreeOrbitOK75_2_3
private theorem elevenThreeOrbitOK75_2Suffix1 : ∀ q∈elevenThreeWires75_2Suffix1, orbitChoiceFast elevenThreeShape75 elevenThreeFix75_2 25 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape75 elevenThreeFix75_2 25 q) elevenThreeWires75_2_1 elevenThreeWires75_2Suffix2 elevenThreeOrbitOK75_2_1 elevenThreeOrbitOK75_2Suffix2
private theorem elevenThreeOrbitOK75_2Suffix0 : ∀ q∈elevenThreeWires75_2Suffix0, orbitChoiceFast elevenThreeShape75 elevenThreeFix75_2 25 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape75 elevenThreeFix75_2 25 q) elevenThreeWires75_2_0 elevenThreeWires75_2Suffix1 elevenThreeOrbitOK75_2_0 elevenThreeOrbitOK75_2Suffix1

theorem elevenThreeOrbitOK75_2 : ∀ q∈elevenThreeWires75_2, orbitChoiceValid elevenThreeShape75 elevenThreeFix75_2 25 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape75 elevenThreeFix75_2 25 q (by decide +kernel) (elevenThreeOrbitOK75_2Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
