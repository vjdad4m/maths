import CardinalityElevenThreeTree113Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK113_3_0 : ∀ q∈elevenThreeWires113_3_0, orbitChoiceFast elevenThreeShape113 elevenThreeFix113_3 140 q := by decide +kernel
private theorem elevenThreeOrbitOK113_3_1 : ∀ q∈elevenThreeWires113_3_1, orbitChoiceFast elevenThreeShape113 elevenThreeFix113_3 140 q := by decide +kernel
private theorem elevenThreeOrbitOK113_3_2 : ∀ q∈elevenThreeWires113_3_2, orbitChoiceFast elevenThreeShape113 elevenThreeFix113_3 140 q := by decide +kernel
private theorem elevenThreeOrbitOK113_3Suffix1 : ∀ q∈elevenThreeWires113_3Suffix1, orbitChoiceFast elevenThreeShape113 elevenThreeFix113_3 140 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape113 elevenThreeFix113_3 140 q) elevenThreeWires113_3_1 elevenThreeWires113_3_2 elevenThreeOrbitOK113_3_1 elevenThreeOrbitOK113_3_2
private theorem elevenThreeOrbitOK113_3Suffix0 : ∀ q∈elevenThreeWires113_3Suffix0, orbitChoiceFast elevenThreeShape113 elevenThreeFix113_3 140 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape113 elevenThreeFix113_3 140 q) elevenThreeWires113_3_0 elevenThreeWires113_3Suffix1 elevenThreeOrbitOK113_3_0 elevenThreeOrbitOK113_3Suffix1

theorem elevenThreeOrbitOK113_3 : ∀ q∈elevenThreeWires113_3, orbitChoiceValid elevenThreeShape113 elevenThreeFix113_3 140 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape113 elevenThreeFix113_3 140 q (by decide +kernel) (elevenThreeOrbitOK113_3Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
