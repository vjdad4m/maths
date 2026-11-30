import CardinalityElevenThreeTree113Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK113_29_0 : ∀ q∈elevenThreeWires113_29_0, orbitChoiceFast elevenThreeShape113 elevenThreeFix113_29 649 q := by decide +kernel
private theorem elevenThreeOrbitOK113_29_1 : ∀ q∈elevenThreeWires113_29_1, orbitChoiceFast elevenThreeShape113 elevenThreeFix113_29 649 q := by decide +kernel
private theorem elevenThreeOrbitOK113_29Suffix0 : ∀ q∈elevenThreeWires113_29Suffix0, orbitChoiceFast elevenThreeShape113 elevenThreeFix113_29 649 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape113 elevenThreeFix113_29 649 q) elevenThreeWires113_29_0 elevenThreeWires113_29_1 elevenThreeOrbitOK113_29_0 elevenThreeOrbitOK113_29_1

theorem elevenThreeOrbitOK113_29 : ∀ q∈elevenThreeWires113_29, orbitChoiceValid elevenThreeShape113 elevenThreeFix113_29 649 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape113 elevenThreeFix113_29 649 q (by decide +kernel) (elevenThreeOrbitOK113_29Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
