import CardinalityElevenThreeTree75Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK75_5_0 : ∀ q∈elevenThreeWires75_5_0, orbitChoiceFast elevenThreeShape75 elevenThreeFix75_5 120 q := by decide +kernel
private theorem elevenThreeOrbitOK75_5_1 : ∀ q∈elevenThreeWires75_5_1, orbitChoiceFast elevenThreeShape75 elevenThreeFix75_5 120 q := by decide +kernel
private theorem elevenThreeOrbitOK75_5Suffix0 : ∀ q∈elevenThreeWires75_5Suffix0, orbitChoiceFast elevenThreeShape75 elevenThreeFix75_5 120 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape75 elevenThreeFix75_5 120 q) elevenThreeWires75_5_0 elevenThreeWires75_5_1 elevenThreeOrbitOK75_5_0 elevenThreeOrbitOK75_5_1

theorem elevenThreeOrbitOK75_5 : ∀ q∈elevenThreeWires75_5, orbitChoiceValid elevenThreeShape75 elevenThreeFix75_5 120 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape75 elevenThreeFix75_5 120 q (by decide +kernel) (elevenThreeOrbitOK75_5Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
