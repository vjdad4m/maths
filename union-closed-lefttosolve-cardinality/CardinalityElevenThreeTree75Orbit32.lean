import CardinalityElevenThreeTree75Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK75_32_0 : ∀ q∈elevenThreeWires75_32_0, orbitChoiceFast elevenThreeShape75 elevenThreeFix75_32 201 q := by decide +kernel
private theorem elevenThreeOrbitOK75_32_1 : ∀ q∈elevenThreeWires75_32_1, orbitChoiceFast elevenThreeShape75 elevenThreeFix75_32 201 q := by decide +kernel
private theorem elevenThreeOrbitOK75_32Suffix0 : ∀ q∈elevenThreeWires75_32Suffix0, orbitChoiceFast elevenThreeShape75 elevenThreeFix75_32 201 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape75 elevenThreeFix75_32 201 q) elevenThreeWires75_32_0 elevenThreeWires75_32_1 elevenThreeOrbitOK75_32_0 elevenThreeOrbitOK75_32_1

theorem elevenThreeOrbitOK75_32 : ∀ q∈elevenThreeWires75_32, orbitChoiceValid elevenThreeShape75 elevenThreeFix75_32 201 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape75 elevenThreeFix75_32 201 q (by decide +kernel) (elevenThreeOrbitOK75_32Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
