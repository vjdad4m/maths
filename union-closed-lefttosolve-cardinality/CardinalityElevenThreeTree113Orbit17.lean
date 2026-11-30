import CardinalityElevenThreeTree113Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK113_17_0 : ∀ q∈elevenThreeWires113_17_0, orbitChoiceFast elevenThreeShape113 elevenThreeFix113_17 661 q := by decide +kernel
private theorem elevenThreeOrbitOK113_17_1 : ∀ q∈elevenThreeWires113_17_1, orbitChoiceFast elevenThreeShape113 elevenThreeFix113_17 661 q := by decide +kernel
private theorem elevenThreeOrbitOK113_17Suffix0 : ∀ q∈elevenThreeWires113_17Suffix0, orbitChoiceFast elevenThreeShape113 elevenThreeFix113_17 661 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape113 elevenThreeFix113_17 661 q) elevenThreeWires113_17_0 elevenThreeWires113_17_1 elevenThreeOrbitOK113_17_0 elevenThreeOrbitOK113_17_1

theorem elevenThreeOrbitOK113_17 : ∀ q∈elevenThreeWires113_17, orbitChoiceValid elevenThreeShape113 elevenThreeFix113_17 661 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape113 elevenThreeFix113_17 661 q (by decide +kernel) (elevenThreeOrbitOK113_17Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
