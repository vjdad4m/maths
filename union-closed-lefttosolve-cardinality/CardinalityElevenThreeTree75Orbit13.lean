import CardinalityElevenThreeTree75Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK75_13_0 : ∀ q∈elevenThreeWires75_13_0, orbitChoiceFast elevenThreeShape75 elevenThreeFix75_13 1609 q := by decide +kernel
private theorem elevenThreeOrbitOK75_13_1 : ∀ q∈elevenThreeWires75_13_1, orbitChoiceFast elevenThreeShape75 elevenThreeFix75_13 1609 q := by decide +kernel
private theorem elevenThreeOrbitOK75_13_2 : ∀ q∈elevenThreeWires75_13_2, orbitChoiceFast elevenThreeShape75 elevenThreeFix75_13 1609 q := by decide +kernel
private theorem elevenThreeOrbitOK75_13Suffix1 : ∀ q∈elevenThreeWires75_13Suffix1, orbitChoiceFast elevenThreeShape75 elevenThreeFix75_13 1609 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape75 elevenThreeFix75_13 1609 q) elevenThreeWires75_13_1 elevenThreeWires75_13_2 elevenThreeOrbitOK75_13_1 elevenThreeOrbitOK75_13_2
private theorem elevenThreeOrbitOK75_13Suffix0 : ∀ q∈elevenThreeWires75_13Suffix0, orbitChoiceFast elevenThreeShape75 elevenThreeFix75_13 1609 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape75 elevenThreeFix75_13 1609 q) elevenThreeWires75_13_0 elevenThreeWires75_13Suffix1 elevenThreeOrbitOK75_13_0 elevenThreeOrbitOK75_13Suffix1

theorem elevenThreeOrbitOK75_13 : ∀ q∈elevenThreeWires75_13, orbitChoiceValid elevenThreeShape75 elevenThreeFix75_13 1609 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape75 elevenThreeFix75_13 1609 q (by decide +kernel) (elevenThreeOrbitOK75_13Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
