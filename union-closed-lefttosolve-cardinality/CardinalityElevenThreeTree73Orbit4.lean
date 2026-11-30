import CardinalityElevenThreeTree73Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK73_4_0 : ∀ q∈elevenThreeWires73_4_0, orbitChoiceFast elevenThreeShape73 elevenThreeFix73_4 1048 q := by decide +kernel
private theorem elevenThreeOrbitOK73_4_1 : ∀ q∈elevenThreeWires73_4_1, orbitChoiceFast elevenThreeShape73 elevenThreeFix73_4 1048 q := by decide +kernel
private theorem elevenThreeOrbitOK73_4Suffix0 : ∀ q∈elevenThreeWires73_4Suffix0, orbitChoiceFast elevenThreeShape73 elevenThreeFix73_4 1048 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape73 elevenThreeFix73_4 1048 q) elevenThreeWires73_4_0 elevenThreeWires73_4_1 elevenThreeOrbitOK73_4_0 elevenThreeOrbitOK73_4_1

theorem elevenThreeOrbitOK73_4 : ∀ q∈elevenThreeWires73_4, orbitChoiceValid elevenThreeShape73 elevenThreeFix73_4 1048 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape73 elevenThreeFix73_4 1048 q (by decide +kernel) (elevenThreeOrbitOK73_4Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
