import CardinalityElevenThreeTree113Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK113_12_0 : ∀ q∈elevenThreeWires113_12_0, orbitChoiceFast elevenThreeShape113 elevenThreeFix113_12 660 q := by decide +kernel
private theorem elevenThreeOrbitOK113_12_1 : ∀ q∈elevenThreeWires113_12_1, orbitChoiceFast elevenThreeShape113 elevenThreeFix113_12 660 q := by decide +kernel
private theorem elevenThreeOrbitOK113_12Suffix0 : ∀ q∈elevenThreeWires113_12Suffix0, orbitChoiceFast elevenThreeShape113 elevenThreeFix113_12 660 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape113 elevenThreeFix113_12 660 q) elevenThreeWires113_12_0 elevenThreeWires113_12_1 elevenThreeOrbitOK113_12_0 elevenThreeOrbitOK113_12_1

theorem elevenThreeOrbitOK113_12 : ∀ q∈elevenThreeWires113_12, orbitChoiceValid elevenThreeShape113 elevenThreeFix113_12 660 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape113 elevenThreeFix113_12 660 q (by decide +kernel) (elevenThreeOrbitOK113_12Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
