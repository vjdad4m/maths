import CardinalityElevenThreeTree75Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK75_27_0 : ∀ q∈elevenThreeWires75_27_0, orbitChoiceFast elevenThreeShape75 elevenThreeFix75_27 200 q := by decide +kernel
private theorem elevenThreeOrbitOK75_27_1 : ∀ q∈elevenThreeWires75_27_1, orbitChoiceFast elevenThreeShape75 elevenThreeFix75_27 200 q := by decide +kernel
private theorem elevenThreeOrbitOK75_27Suffix0 : ∀ q∈elevenThreeWires75_27Suffix0, orbitChoiceFast elevenThreeShape75 elevenThreeFix75_27 200 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape75 elevenThreeFix75_27 200 q) elevenThreeWires75_27_0 elevenThreeWires75_27_1 elevenThreeOrbitOK75_27_0 elevenThreeOrbitOK75_27_1

theorem elevenThreeOrbitOK75_27 : ∀ q∈elevenThreeWires75_27, orbitChoiceValid elevenThreeShape75 elevenThreeFix75_27 200 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape75 elevenThreeFix75_27 200 q (by decide +kernel) (elevenThreeOrbitOK75_27Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
