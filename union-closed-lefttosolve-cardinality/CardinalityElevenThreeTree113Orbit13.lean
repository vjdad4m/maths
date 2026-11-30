import CardinalityElevenThreeTree113Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK113_13_0 : ∀ q∈elevenThreeWires113_13_0, orbitChoiceFast elevenThreeShape113 elevenThreeFix113_13 148 q := by decide +kernel

theorem elevenThreeOrbitOK113_13 : ∀ q∈elevenThreeWires113_13, orbitChoiceValid elevenThreeShape113 elevenThreeFix113_13 148 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape113 elevenThreeFix113_13 148 q (by decide +kernel) (elevenThreeOrbitOK113_13_0 q hq)

end UnionClosedBoundary.FiniteMask
