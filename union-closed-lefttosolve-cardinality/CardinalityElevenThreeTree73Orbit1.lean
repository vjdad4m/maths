import CardinalityElevenThreeTree73Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK73_1_0 : ∀ q∈elevenThreeWires73_1_0, orbitChoiceFast elevenThreeShape73 elevenThreeFix73_1 25 q := by decide +kernel
private theorem elevenThreeOrbitOK73_1_1 : ∀ q∈elevenThreeWires73_1_1, orbitChoiceFast elevenThreeShape73 elevenThreeFix73_1 25 q := by decide +kernel
private theorem elevenThreeOrbitOK73_1_2 : ∀ q∈elevenThreeWires73_1_2, orbitChoiceFast elevenThreeShape73 elevenThreeFix73_1 25 q := by decide +kernel
private theorem elevenThreeOrbitOK73_1Suffix1 : ∀ q∈elevenThreeWires73_1Suffix1, orbitChoiceFast elevenThreeShape73 elevenThreeFix73_1 25 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape73 elevenThreeFix73_1 25 q) elevenThreeWires73_1_1 elevenThreeWires73_1_2 elevenThreeOrbitOK73_1_1 elevenThreeOrbitOK73_1_2
private theorem elevenThreeOrbitOK73_1Suffix0 : ∀ q∈elevenThreeWires73_1Suffix0, orbitChoiceFast elevenThreeShape73 elevenThreeFix73_1 25 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape73 elevenThreeFix73_1 25 q) elevenThreeWires73_1_0 elevenThreeWires73_1Suffix1 elevenThreeOrbitOK73_1_0 elevenThreeOrbitOK73_1Suffix1

theorem elevenThreeOrbitOK73_1 : ∀ q∈elevenThreeWires73_1, orbitChoiceValid elevenThreeShape73 elevenThreeFix73_1 25 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape73 elevenThreeFix73_1 25 q (by decide +kernel) (elevenThreeOrbitOK73_1Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
