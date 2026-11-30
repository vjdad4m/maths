import CardinalityElevenThreeTree73Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK73_2_0 : ∀ q∈elevenThreeWires73_2_0, orbitChoiceFast elevenThreeShape73 elevenThreeFix73_2 57 q := by decide +kernel
private theorem elevenThreeOrbitOK73_2_1 : ∀ q∈elevenThreeWires73_2_1, orbitChoiceFast elevenThreeShape73 elevenThreeFix73_2 57 q := by decide +kernel
private theorem elevenThreeOrbitOK73_2_2 : ∀ q∈elevenThreeWires73_2_2, orbitChoiceFast elevenThreeShape73 elevenThreeFix73_2 57 q := by decide +kernel
private theorem elevenThreeOrbitOK73_2Suffix1 : ∀ q∈elevenThreeWires73_2Suffix1, orbitChoiceFast elevenThreeShape73 elevenThreeFix73_2 57 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape73 elevenThreeFix73_2 57 q) elevenThreeWires73_2_1 elevenThreeWires73_2_2 elevenThreeOrbitOK73_2_1 elevenThreeOrbitOK73_2_2
private theorem elevenThreeOrbitOK73_2Suffix0 : ∀ q∈elevenThreeWires73_2Suffix0, orbitChoiceFast elevenThreeShape73 elevenThreeFix73_2 57 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape73 elevenThreeFix73_2 57 q) elevenThreeWires73_2_0 elevenThreeWires73_2Suffix1 elevenThreeOrbitOK73_2_0 elevenThreeOrbitOK73_2Suffix1

theorem elevenThreeOrbitOK73_2 : ∀ q∈elevenThreeWires73_2, orbitChoiceValid elevenThreeShape73 elevenThreeFix73_2 57 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape73 elevenThreeFix73_2 57 q (by decide +kernel) (elevenThreeOrbitOK73_2Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
