import CardinalityElevenThreeTree75Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK75_1_0 : ∀ q∈elevenThreeWires75_1_0, orbitChoiceFast elevenThreeShape75 elevenThreeFix75_1 57 q := by decide +kernel
private theorem elevenThreeOrbitOK75_1_1 : ∀ q∈elevenThreeWires75_1_1, orbitChoiceFast elevenThreeShape75 elevenThreeFix75_1 57 q := by decide +kernel
private theorem elevenThreeOrbitOK75_1_2 : ∀ q∈elevenThreeWires75_1_2, orbitChoiceFast elevenThreeShape75 elevenThreeFix75_1 57 q := by decide +kernel
private theorem elevenThreeOrbitOK75_1_3 : ∀ q∈elevenThreeWires75_1_3, orbitChoiceFast elevenThreeShape75 elevenThreeFix75_1 57 q := by decide +kernel
private theorem elevenThreeOrbitOK75_1_4 : ∀ q∈elevenThreeWires75_1_4, orbitChoiceFast elevenThreeShape75 elevenThreeFix75_1 57 q := by decide +kernel
private theorem elevenThreeOrbitOK75_1Suffix3 : ∀ q∈elevenThreeWires75_1Suffix3, orbitChoiceFast elevenThreeShape75 elevenThreeFix75_1 57 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape75 elevenThreeFix75_1 57 q) elevenThreeWires75_1_3 elevenThreeWires75_1_4 elevenThreeOrbitOK75_1_3 elevenThreeOrbitOK75_1_4
private theorem elevenThreeOrbitOK75_1Suffix2 : ∀ q∈elevenThreeWires75_1Suffix2, orbitChoiceFast elevenThreeShape75 elevenThreeFix75_1 57 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape75 elevenThreeFix75_1 57 q) elevenThreeWires75_1_2 elevenThreeWires75_1Suffix3 elevenThreeOrbitOK75_1_2 elevenThreeOrbitOK75_1Suffix3
private theorem elevenThreeOrbitOK75_1Suffix1 : ∀ q∈elevenThreeWires75_1Suffix1, orbitChoiceFast elevenThreeShape75 elevenThreeFix75_1 57 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape75 elevenThreeFix75_1 57 q) elevenThreeWires75_1_1 elevenThreeWires75_1Suffix2 elevenThreeOrbitOK75_1_1 elevenThreeOrbitOK75_1Suffix2
private theorem elevenThreeOrbitOK75_1Suffix0 : ∀ q∈elevenThreeWires75_1Suffix0, orbitChoiceFast elevenThreeShape75 elevenThreeFix75_1 57 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape75 elevenThreeFix75_1 57 q) elevenThreeWires75_1_0 elevenThreeWires75_1Suffix1 elevenThreeOrbitOK75_1_0 elevenThreeOrbitOK75_1Suffix1

theorem elevenThreeOrbitOK75_1 : ∀ q∈elevenThreeWires75_1, orbitChoiceValid elevenThreeShape75 elevenThreeFix75_1 57 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape75 elevenThreeFix75_1 57 q (by decide +kernel) (elevenThreeOrbitOK75_1Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
