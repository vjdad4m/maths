import CardinalityElevenThreeTree75Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK75_19_0 : ∀ q∈elevenThreeWires75_19_0, orbitChoiceFast elevenThreeShape75 elevenThreeFix75_19 1640 q := by decide +kernel
private theorem elevenThreeOrbitOK75_19_1 : ∀ q∈elevenThreeWires75_19_1, orbitChoiceFast elevenThreeShape75 elevenThreeFix75_19 1640 q := by decide +kernel
private theorem elevenThreeOrbitOK75_19Suffix0 : ∀ q∈elevenThreeWires75_19Suffix0, orbitChoiceFast elevenThreeShape75 elevenThreeFix75_19 1640 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape75 elevenThreeFix75_19 1640 q) elevenThreeWires75_19_0 elevenThreeWires75_19_1 elevenThreeOrbitOK75_19_0 elevenThreeOrbitOK75_19_1

theorem elevenThreeOrbitOK75_19 : ∀ q∈elevenThreeWires75_19, orbitChoiceValid elevenThreeShape75 elevenThreeFix75_19 1640 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape75 elevenThreeFix75_19 1640 q (by decide +kernel) (elevenThreeOrbitOK75_19Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
