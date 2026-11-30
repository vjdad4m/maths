import CardinalityElevenThreeTree73Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK73_3_0 : ∀ q∈elevenThreeWires73_3_0, orbitChoiceFast elevenThreeShape73 elevenThreeFix73_3 1033 q := by decide +kernel
private theorem elevenThreeOrbitOK73_3_1 : ∀ q∈elevenThreeWires73_3_1, orbitChoiceFast elevenThreeShape73 elevenThreeFix73_3 1033 q := by decide +kernel
private theorem elevenThreeOrbitOK73_3Suffix0 : ∀ q∈elevenThreeWires73_3Suffix0, orbitChoiceFast elevenThreeShape73 elevenThreeFix73_3 1033 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape73 elevenThreeFix73_3 1033 q) elevenThreeWires73_3_0 elevenThreeWires73_3_1 elevenThreeOrbitOK73_3_0 elevenThreeOrbitOK73_3_1

theorem elevenThreeOrbitOK73_3 : ∀ q∈elevenThreeWires73_3, orbitChoiceValid elevenThreeShape73 elevenThreeFix73_3 1033 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape73 elevenThreeFix73_3 1033 q (by decide +kernel) (elevenThreeOrbitOK73_3Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
