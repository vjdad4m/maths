import CardinalityElevenThreeTree113Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK113_1_0 : ∀ q∈elevenThreeWires113_1_0, orbitChoiceFast elevenThreeShape113 elevenThreeFix113_1 388 q := by decide +kernel
private theorem elevenThreeOrbitOK113_1_1 : ∀ q∈elevenThreeWires113_1_1, orbitChoiceFast elevenThreeShape113 elevenThreeFix113_1 388 q := by decide +kernel
private theorem elevenThreeOrbitOK113_1_2 : ∀ q∈elevenThreeWires113_1_2, orbitChoiceFast elevenThreeShape113 elevenThreeFix113_1 388 q := by decide +kernel
private theorem elevenThreeOrbitOK113_1Suffix1 : ∀ q∈elevenThreeWires113_1Suffix1, orbitChoiceFast elevenThreeShape113 elevenThreeFix113_1 388 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape113 elevenThreeFix113_1 388 q) elevenThreeWires113_1_1 elevenThreeWires113_1_2 elevenThreeOrbitOK113_1_1 elevenThreeOrbitOK113_1_2
private theorem elevenThreeOrbitOK113_1Suffix0 : ∀ q∈elevenThreeWires113_1Suffix0, orbitChoiceFast elevenThreeShape113 elevenThreeFix113_1 388 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape113 elevenThreeFix113_1 388 q) elevenThreeWires113_1_0 elevenThreeWires113_1Suffix1 elevenThreeOrbitOK113_1_0 elevenThreeOrbitOK113_1Suffix1

theorem elevenThreeOrbitOK113_1 : ∀ q∈elevenThreeWires113_1, orbitChoiceValid elevenThreeShape113 elevenThreeFix113_1 388 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape113 elevenThreeFix113_1 388 q (by decide +kernel) (elevenThreeOrbitOK113_1Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
