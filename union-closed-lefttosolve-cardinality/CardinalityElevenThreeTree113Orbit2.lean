import CardinalityElevenThreeTree113Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK113_2_0 : ∀ q∈elevenThreeWires113_2_0, orbitChoiceFast elevenThreeShape113 elevenThreeFix113_2 396 q := by decide +kernel
private theorem elevenThreeOrbitOK113_2_1 : ∀ q∈elevenThreeWires113_2_1, orbitChoiceFast elevenThreeShape113 elevenThreeFix113_2 396 q := by decide +kernel
private theorem elevenThreeOrbitOK113_2_2 : ∀ q∈elevenThreeWires113_2_2, orbitChoiceFast elevenThreeShape113 elevenThreeFix113_2 396 q := by decide +kernel
private theorem elevenThreeOrbitOK113_2_3 : ∀ q∈elevenThreeWires113_2_3, orbitChoiceFast elevenThreeShape113 elevenThreeFix113_2 396 q := by decide +kernel
private theorem elevenThreeOrbitOK113_2_4 : ∀ q∈elevenThreeWires113_2_4, orbitChoiceFast elevenThreeShape113 elevenThreeFix113_2 396 q := by decide +kernel
private theorem elevenThreeOrbitOK113_2Suffix3 : ∀ q∈elevenThreeWires113_2Suffix3, orbitChoiceFast elevenThreeShape113 elevenThreeFix113_2 396 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape113 elevenThreeFix113_2 396 q) elevenThreeWires113_2_3 elevenThreeWires113_2_4 elevenThreeOrbitOK113_2_3 elevenThreeOrbitOK113_2_4
private theorem elevenThreeOrbitOK113_2Suffix2 : ∀ q∈elevenThreeWires113_2Suffix2, orbitChoiceFast elevenThreeShape113 elevenThreeFix113_2 396 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape113 elevenThreeFix113_2 396 q) elevenThreeWires113_2_2 elevenThreeWires113_2Suffix3 elevenThreeOrbitOK113_2_2 elevenThreeOrbitOK113_2Suffix3
private theorem elevenThreeOrbitOK113_2Suffix1 : ∀ q∈elevenThreeWires113_2Suffix1, orbitChoiceFast elevenThreeShape113 elevenThreeFix113_2 396 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape113 elevenThreeFix113_2 396 q) elevenThreeWires113_2_1 elevenThreeWires113_2Suffix2 elevenThreeOrbitOK113_2_1 elevenThreeOrbitOK113_2Suffix2
private theorem elevenThreeOrbitOK113_2Suffix0 : ∀ q∈elevenThreeWires113_2Suffix0, orbitChoiceFast elevenThreeShape113 elevenThreeFix113_2 396 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape113 elevenThreeFix113_2 396 q) elevenThreeWires113_2_0 elevenThreeWires113_2Suffix1 elevenThreeOrbitOK113_2_0 elevenThreeOrbitOK113_2Suffix1

theorem elevenThreeOrbitOK113_2 : ∀ q∈elevenThreeWires113_2, orbitChoiceValid elevenThreeShape113 elevenThreeFix113_2 396 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape113 elevenThreeFix113_2 396 q (by decide +kernel) (elevenThreeOrbitOK113_2Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
