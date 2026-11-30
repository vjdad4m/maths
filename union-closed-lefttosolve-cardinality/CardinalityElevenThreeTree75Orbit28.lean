import CardinalityElevenThreeTree75Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK75_28_0 : ∀ q∈elevenThreeWires75_28_0, orbitChoiceFast elevenThreeShape75 elevenThreeFix75_28 88 q := by decide +kernel
private theorem elevenThreeOrbitOK75_28_1 : ∀ q∈elevenThreeWires75_28_1, orbitChoiceFast elevenThreeShape75 elevenThreeFix75_28 88 q := by decide +kernel
private theorem elevenThreeOrbitOK75_28Suffix0 : ∀ q∈elevenThreeWires75_28Suffix0, orbitChoiceFast elevenThreeShape75 elevenThreeFix75_28 88 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape75 elevenThreeFix75_28 88 q) elevenThreeWires75_28_0 elevenThreeWires75_28_1 elevenThreeOrbitOK75_28_0 elevenThreeOrbitOK75_28_1

theorem elevenThreeOrbitOK75_28 : ∀ q∈elevenThreeWires75_28, orbitChoiceValid elevenThreeShape75 elevenThreeFix75_28 88 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape75 elevenThreeFix75_28 88 q (by decide +kernel) (elevenThreeOrbitOK75_28Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
