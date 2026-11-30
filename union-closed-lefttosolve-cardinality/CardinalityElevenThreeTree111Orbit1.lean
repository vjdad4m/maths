import CardinalityElevenThreeTree111Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK111_1_0 : ∀ q∈elevenThreeWires111_1_0, orbitChoiceFast elevenThreeShape111 elevenThreeFix111_1 196 q := by decide +kernel
private theorem elevenThreeOrbitOK111_1_1 : ∀ q∈elevenThreeWires111_1_1, orbitChoiceFast elevenThreeShape111 elevenThreeFix111_1 196 q := by decide +kernel
private theorem elevenThreeOrbitOK111_1Suffix0 : ∀ q∈elevenThreeWires111_1Suffix0, orbitChoiceFast elevenThreeShape111 elevenThreeFix111_1 196 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape111 elevenThreeFix111_1 196 q) elevenThreeWires111_1_0 elevenThreeWires111_1_1 elevenThreeOrbitOK111_1_0 elevenThreeOrbitOK111_1_1

theorem elevenThreeOrbitOK111_1 : ∀ q∈elevenThreeWires111_1, orbitChoiceValid elevenThreeShape111 elevenThreeFix111_1 196 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape111 elevenThreeFix111_1 196 q (by decide +kernel) (elevenThreeOrbitOK111_1Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
