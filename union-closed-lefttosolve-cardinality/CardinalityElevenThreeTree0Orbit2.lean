import CardinalityElevenThreeTree0Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK0_2_0 : ∀ q∈elevenThreeWires0_2_0, orbitChoiceFast elevenThreeShape0 elevenThreeFix0_2 97 q := by decide +kernel

theorem elevenThreeOrbitOK0_2 : ∀ q∈elevenThreeWires0_2, orbitChoiceValid elevenThreeShape0 elevenThreeFix0_2 97 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape0 elevenThreeFix0_2 97 q (by decide +kernel) (elevenThreeOrbitOK0_2_0 q hq)

end UnionClosedBoundary.FiniteMask
