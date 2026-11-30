import CardinalityElevenThreeTree73Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK73_5_0 : ∀ q∈elevenThreeWires73_5_0, orbitChoiceFast elevenThreeShape73 elevenThreeFix73_5 56 q := by decide +kernel
private theorem elevenThreeOrbitOK73_5_1 : ∀ q∈elevenThreeWires73_5_1, orbitChoiceFast elevenThreeShape73 elevenThreeFix73_5 56 q := by decide +kernel
private theorem elevenThreeOrbitOK73_5Suffix0 : ∀ q∈elevenThreeWires73_5Suffix0, orbitChoiceFast elevenThreeShape73 elevenThreeFix73_5 56 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape73 elevenThreeFix73_5 56 q) elevenThreeWires73_5_0 elevenThreeWires73_5_1 elevenThreeOrbitOK73_5_0 elevenThreeOrbitOK73_5_1

theorem elevenThreeOrbitOK73_5 : ∀ q∈elevenThreeWires73_5, orbitChoiceValid elevenThreeShape73 elevenThreeFix73_5 56 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape73 elevenThreeFix73_5 56 q (by decide +kernel) (elevenThreeOrbitOK73_5Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
