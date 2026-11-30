import CardinalityElevenThreeTree111Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK111_2_0 : ∀ q∈elevenThreeWires111_2_0, orbitChoiceFast elevenThreeShape111 elevenThreeFix111_2 76 q := by decide +kernel
private theorem elevenThreeOrbitOK111_2_1 : ∀ q∈elevenThreeWires111_2_1, orbitChoiceFast elevenThreeShape111 elevenThreeFix111_2 76 q := by decide +kernel
private theorem elevenThreeOrbitOK111_2Suffix0 : ∀ q∈elevenThreeWires111_2Suffix0, orbitChoiceFast elevenThreeShape111 elevenThreeFix111_2 76 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape111 elevenThreeFix111_2 76 q) elevenThreeWires111_2_0 elevenThreeWires111_2_1 elevenThreeOrbitOK111_2_0 elevenThreeOrbitOK111_2_1

theorem elevenThreeOrbitOK111_2 : ∀ q∈elevenThreeWires111_2, orbitChoiceValid elevenThreeShape111 elevenThreeFix111_2 76 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape111 elevenThreeFix111_2 76 q (by decide +kernel) (elevenThreeOrbitOK111_2Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
