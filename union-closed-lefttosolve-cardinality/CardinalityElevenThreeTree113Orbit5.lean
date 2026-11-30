import CardinalityElevenThreeTree113Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK113_5_0 : ∀ q∈elevenThreeWires113_5_0, orbitChoiceFast elevenThreeShape113 elevenThreeFix113_5 141 q := by decide +kernel
private theorem elevenThreeOrbitOK113_5_1 : ∀ q∈elevenThreeWires113_5_1, orbitChoiceFast elevenThreeShape113 elevenThreeFix113_5 141 q := by decide +kernel
private theorem elevenThreeOrbitOK113_5_2 : ∀ q∈elevenThreeWires113_5_2, orbitChoiceFast elevenThreeShape113 elevenThreeFix113_5 141 q := by decide +kernel
private theorem elevenThreeOrbitOK113_5Suffix1 : ∀ q∈elevenThreeWires113_5Suffix1, orbitChoiceFast elevenThreeShape113 elevenThreeFix113_5 141 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape113 elevenThreeFix113_5 141 q) elevenThreeWires113_5_1 elevenThreeWires113_5_2 elevenThreeOrbitOK113_5_1 elevenThreeOrbitOK113_5_2
private theorem elevenThreeOrbitOK113_5Suffix0 : ∀ q∈elevenThreeWires113_5Suffix0, orbitChoiceFast elevenThreeShape113 elevenThreeFix113_5 141 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape113 elevenThreeFix113_5 141 q) elevenThreeWires113_5_0 elevenThreeWires113_5Suffix1 elevenThreeOrbitOK113_5_0 elevenThreeOrbitOK113_5Suffix1

theorem elevenThreeOrbitOK113_5 : ∀ q∈elevenThreeWires113_5, orbitChoiceValid elevenThreeShape113 elevenThreeFix113_5 141 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape113 elevenThreeFix113_5 141 q (by decide +kernel) (elevenThreeOrbitOK113_5Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
