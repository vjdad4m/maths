import CardinalityElevenThreeTree113Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK113_14_0 : ∀ q∈elevenThreeWires113_14_0, orbitChoiceFast elevenThreeShape113 elevenThreeFix113_14 532 q := by decide +kernel

theorem elevenThreeOrbitOK113_14 : ∀ q∈elevenThreeWires113_14, orbitChoiceValid elevenThreeShape113 elevenThreeFix113_14 532 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape113 elevenThreeFix113_14 532 q (by decide +kernel) (elevenThreeOrbitOK113_14_0 q hq)

end UnionClosedBoundary.FiniteMask
