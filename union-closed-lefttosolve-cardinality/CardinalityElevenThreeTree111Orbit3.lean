import CardinalityElevenThreeTree111Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK111_3_0 : ∀ q∈elevenThreeWires111_3_0, orbitChoiceFast elevenThreeShape111 elevenThreeFix111_3 69 q := by decide +kernel
private theorem elevenThreeOrbitOK111_3_1 : ∀ q∈elevenThreeWires111_3_1, orbitChoiceFast elevenThreeShape111 elevenThreeFix111_3 69 q := by decide +kernel
private theorem elevenThreeOrbitOK111_3Suffix0 : ∀ q∈elevenThreeWires111_3Suffix0, orbitChoiceFast elevenThreeShape111 elevenThreeFix111_3 69 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape111 elevenThreeFix111_3 69 q) elevenThreeWires111_3_0 elevenThreeWires111_3_1 elevenThreeOrbitOK111_3_0 elevenThreeOrbitOK111_3_1

theorem elevenThreeOrbitOK111_3 : ∀ q∈elevenThreeWires111_3, orbitChoiceValid elevenThreeShape111 elevenThreeFix111_3 69 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape111 elevenThreeFix111_3 69 q (by decide +kernel) (elevenThreeOrbitOK111_3Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
