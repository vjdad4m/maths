import CardinalityElevenThreeTree111Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK111_5_0 : ∀ q∈elevenThreeWires111_5_0, orbitChoiceFast elevenThreeShape111 elevenThreeFix111_5 204 q := by decide +kernel
private theorem elevenThreeOrbitOK111_5_1 : ∀ q∈elevenThreeWires111_5_1, orbitChoiceFast elevenThreeShape111 elevenThreeFix111_5 204 q := by decide +kernel
private theorem elevenThreeOrbitOK111_5Suffix0 : ∀ q∈elevenThreeWires111_5Suffix0, orbitChoiceFast elevenThreeShape111 elevenThreeFix111_5 204 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape111 elevenThreeFix111_5 204 q) elevenThreeWires111_5_0 elevenThreeWires111_5_1 elevenThreeOrbitOK111_5_0 elevenThreeOrbitOK111_5_1

theorem elevenThreeOrbitOK111_5 : ∀ q∈elevenThreeWires111_5, orbitChoiceValid elevenThreeShape111 elevenThreeFix111_5 204 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape111 elevenThreeFix111_5 204 q (by decide +kernel) (elevenThreeOrbitOK111_5Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
