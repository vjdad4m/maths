import CardinalityElevenThreeTree113Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK113_4_0 : ∀ q∈elevenThreeWires113_4_0, orbitChoiceFast elevenThreeShape113 elevenThreeFix113_4 389 q := by decide +kernel
private theorem elevenThreeOrbitOK113_4_1 : ∀ q∈elevenThreeWires113_4_1, orbitChoiceFast elevenThreeShape113 elevenThreeFix113_4 389 q := by decide +kernel
private theorem elevenThreeOrbitOK113_4_2 : ∀ q∈elevenThreeWires113_4_2, orbitChoiceFast elevenThreeShape113 elevenThreeFix113_4 389 q := by decide +kernel
private theorem elevenThreeOrbitOK113_4Suffix1 : ∀ q∈elevenThreeWires113_4Suffix1, orbitChoiceFast elevenThreeShape113 elevenThreeFix113_4 389 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape113 elevenThreeFix113_4 389 q) elevenThreeWires113_4_1 elevenThreeWires113_4_2 elevenThreeOrbitOK113_4_1 elevenThreeOrbitOK113_4_2
private theorem elevenThreeOrbitOK113_4Suffix0 : ∀ q∈elevenThreeWires113_4Suffix0, orbitChoiceFast elevenThreeShape113 elevenThreeFix113_4 389 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape113 elevenThreeFix113_4 389 q) elevenThreeWires113_4_0 elevenThreeWires113_4Suffix1 elevenThreeOrbitOK113_4_0 elevenThreeOrbitOK113_4Suffix1

theorem elevenThreeOrbitOK113_4 : ∀ q∈elevenThreeWires113_4, orbitChoiceValid elevenThreeShape113 elevenThreeFix113_4 389 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape113 elevenThreeFix113_4 389 q (by decide +kernel) (elevenThreeOrbitOK113_4Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
