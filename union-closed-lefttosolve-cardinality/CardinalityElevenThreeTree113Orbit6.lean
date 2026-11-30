import CardinalityElevenThreeTree113Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK113_6_0 : ∀ q∈elevenThreeWires113_6_0, orbitChoiceFast elevenThreeShape113 elevenThreeFix113_6 133 q := by decide +kernel
private theorem elevenThreeOrbitOK113_6_1 : ∀ q∈elevenThreeWires113_6_1, orbitChoiceFast elevenThreeShape113 elevenThreeFix113_6 133 q := by decide +kernel
private theorem elevenThreeOrbitOK113_6Suffix0 : ∀ q∈elevenThreeWires113_6Suffix0, orbitChoiceFast elevenThreeShape113 elevenThreeFix113_6 133 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape113 elevenThreeFix113_6 133 q) elevenThreeWires113_6_0 elevenThreeWires113_6_1 elevenThreeOrbitOK113_6_0 elevenThreeOrbitOK113_6_1

theorem elevenThreeOrbitOK113_6 : ∀ q∈elevenThreeWires113_6, orbitChoiceValid elevenThreeShape113 elevenThreeFix113_6 133 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape113 elevenThreeFix113_6 133 q (by decide +kernel) (elevenThreeOrbitOK113_6Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
