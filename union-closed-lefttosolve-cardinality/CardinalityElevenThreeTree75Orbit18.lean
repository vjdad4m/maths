import CardinalityElevenThreeTree75Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK75_18_0 : ∀ q∈elevenThreeWires75_18_0, orbitChoiceFast elevenThreeShape75 elevenThreeFix75_18 104 q := by decide +kernel
private theorem elevenThreeOrbitOK75_18_1 : ∀ q∈elevenThreeWires75_18_1, orbitChoiceFast elevenThreeShape75 elevenThreeFix75_18 104 q := by decide +kernel
private theorem elevenThreeOrbitOK75_18Suffix0 : ∀ q∈elevenThreeWires75_18Suffix0, orbitChoiceFast elevenThreeShape75 elevenThreeFix75_18 104 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape75 elevenThreeFix75_18 104 q) elevenThreeWires75_18_0 elevenThreeWires75_18_1 elevenThreeOrbitOK75_18_0 elevenThreeOrbitOK75_18_1

theorem elevenThreeOrbitOK75_18 : ∀ q∈elevenThreeWires75_18, orbitChoiceValid elevenThreeShape75 elevenThreeFix75_18 104 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape75 elevenThreeFix75_18 104 q (by decide +kernel) (elevenThreeOrbitOK75_18Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
