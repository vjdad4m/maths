import CardinalityElevenThreeTree75Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK75_6_0 : ∀ q∈elevenThreeWires75_6_0, orbitChoiceFast elevenThreeShape75 elevenThreeFix75_6 121 q := by decide +kernel
private theorem elevenThreeOrbitOK75_6_1 : ∀ q∈elevenThreeWires75_6_1, orbitChoiceFast elevenThreeShape75 elevenThreeFix75_6 121 q := by decide +kernel
private theorem elevenThreeOrbitOK75_6_2 : ∀ q∈elevenThreeWires75_6_2, orbitChoiceFast elevenThreeShape75 elevenThreeFix75_6 121 q := by decide +kernel
private theorem elevenThreeOrbitOK75_6_3 : ∀ q∈elevenThreeWires75_6_3, orbitChoiceFast elevenThreeShape75 elevenThreeFix75_6 121 q := by decide +kernel
private theorem elevenThreeOrbitOK75_6Suffix2 : ∀ q∈elevenThreeWires75_6Suffix2, orbitChoiceFast elevenThreeShape75 elevenThreeFix75_6 121 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape75 elevenThreeFix75_6 121 q) elevenThreeWires75_6_2 elevenThreeWires75_6_3 elevenThreeOrbitOK75_6_2 elevenThreeOrbitOK75_6_3
private theorem elevenThreeOrbitOK75_6Suffix1 : ∀ q∈elevenThreeWires75_6Suffix1, orbitChoiceFast elevenThreeShape75 elevenThreeFix75_6 121 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape75 elevenThreeFix75_6 121 q) elevenThreeWires75_6_1 elevenThreeWires75_6Suffix2 elevenThreeOrbitOK75_6_1 elevenThreeOrbitOK75_6Suffix2
private theorem elevenThreeOrbitOK75_6Suffix0 : ∀ q∈elevenThreeWires75_6Suffix0, orbitChoiceFast elevenThreeShape75 elevenThreeFix75_6 121 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape75 elevenThreeFix75_6 121 q) elevenThreeWires75_6_0 elevenThreeWires75_6Suffix1 elevenThreeOrbitOK75_6_0 elevenThreeOrbitOK75_6Suffix1

theorem elevenThreeOrbitOK75_6 : ∀ q∈elevenThreeWires75_6, orbitChoiceValid elevenThreeShape75 elevenThreeFix75_6 121 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape75 elevenThreeFix75_6 121 q (by decide +kernel) (elevenThreeOrbitOK75_6Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
