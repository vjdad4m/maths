import CardinalityElevenThreeTree111Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK111_4_0 : ∀ q∈elevenThreeWires111_4_0, orbitChoiceFast elevenThreeShape111 elevenThreeFix111_4 1604 q := by decide +kernel
private theorem elevenThreeOrbitOK111_4_1 : ∀ q∈elevenThreeWires111_4_1, orbitChoiceFast elevenThreeShape111 elevenThreeFix111_4 1604 q := by decide +kernel
private theorem elevenThreeOrbitOK111_4Suffix0 : ∀ q∈elevenThreeWires111_4Suffix0, orbitChoiceFast elevenThreeShape111 elevenThreeFix111_4 1604 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape111 elevenThreeFix111_4 1604 q) elevenThreeWires111_4_0 elevenThreeWires111_4_1 elevenThreeOrbitOK111_4_0 elevenThreeOrbitOK111_4_1

theorem elevenThreeOrbitOK111_4 : ∀ q∈elevenThreeWires111_4, orbitChoiceValid elevenThreeShape111 elevenThreeFix111_4 1604 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape111 elevenThreeFix111_4 1604 q (by decide +kernel) (elevenThreeOrbitOK111_4Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
