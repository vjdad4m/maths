import CardinalityElevenThreeTree113Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK113_27_0 : ∀ q∈elevenThreeWires113_27_0, orbitChoiceFast elevenThreeShape113 elevenThreeFix113_27 664 q := by decide +kernel
private theorem elevenThreeOrbitOK113_27_1 : ∀ q∈elevenThreeWires113_27_1, orbitChoiceFast elevenThreeShape113 elevenThreeFix113_27 664 q := by decide +kernel
private theorem elevenThreeOrbitOK113_27Suffix0 : ∀ q∈elevenThreeWires113_27Suffix0, orbitChoiceFast elevenThreeShape113 elevenThreeFix113_27 664 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape113 elevenThreeFix113_27 664 q) elevenThreeWires113_27_0 elevenThreeWires113_27_1 elevenThreeOrbitOK113_27_0 elevenThreeOrbitOK113_27_1

theorem elevenThreeOrbitOK113_27 : ∀ q∈elevenThreeWires113_27, orbitChoiceValid elevenThreeShape113 elevenThreeFix113_27 664 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape113 elevenThreeFix113_27 664 q (by decide +kernel) (elevenThreeOrbitOK113_27Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
