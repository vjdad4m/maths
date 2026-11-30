import CardinalityElevenThreeTree75Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK75_25_0 : ∀ q∈elevenThreeWires75_25_0, orbitChoiceFast elevenThreeShape75 elevenThreeFix75_25 74 q := by decide +kernel
private theorem elevenThreeOrbitOK75_25_1 : ∀ q∈elevenThreeWires75_25_1, orbitChoiceFast elevenThreeShape75 elevenThreeFix75_25 74 q := by decide +kernel
private theorem elevenThreeOrbitOK75_25Suffix0 : ∀ q∈elevenThreeWires75_25Suffix0, orbitChoiceFast elevenThreeShape75 elevenThreeFix75_25 74 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape75 elevenThreeFix75_25 74 q) elevenThreeWires75_25_0 elevenThreeWires75_25_1 elevenThreeOrbitOK75_25_0 elevenThreeOrbitOK75_25_1

theorem elevenThreeOrbitOK75_25 : ∀ q∈elevenThreeWires75_25, orbitChoiceValid elevenThreeShape75 elevenThreeFix75_25 74 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape75 elevenThreeFix75_25 74 q (by decide +kernel) (elevenThreeOrbitOK75_25Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
