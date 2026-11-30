import CardinalityElevenThreeTree113Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK113_28_0 : ∀ q∈elevenThreeWires113_28_0, orbitChoiceFast elevenThreeShape113 elevenThreeFix113_28 648 q := by decide +kernel
private theorem elevenThreeOrbitOK113_28_1 : ∀ q∈elevenThreeWires113_28_1, orbitChoiceFast elevenThreeShape113 elevenThreeFix113_28 648 q := by decide +kernel
private theorem elevenThreeOrbitOK113_28Suffix0 : ∀ q∈elevenThreeWires113_28Suffix0, orbitChoiceFast elevenThreeShape113 elevenThreeFix113_28 648 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape113 elevenThreeFix113_28 648 q) elevenThreeWires113_28_0 elevenThreeWires113_28_1 elevenThreeOrbitOK113_28_0 elevenThreeOrbitOK113_28_1

theorem elevenThreeOrbitOK113_28 : ∀ q∈elevenThreeWires113_28, orbitChoiceValid elevenThreeShape113 elevenThreeFix113_28 648 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape113 elevenThreeFix113_28 648 q (by decide +kernel) (elevenThreeOrbitOK113_28Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
