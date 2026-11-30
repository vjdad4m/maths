import CardinalityElevenThreeTree0Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK0_1_0 : ∀ q∈elevenThreeWires0_1_0, orbitChoiceFast elevenThreeShape0 elevenThreeFix0_1 1537 q := by decide +kernel

theorem elevenThreeOrbitOK0_1 : ∀ q∈elevenThreeWires0_1, orbitChoiceValid elevenThreeShape0 elevenThreeFix0_1 1537 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape0 elevenThreeFix0_1 1537 q (by decide +kernel) (elevenThreeOrbitOK0_1_0 q hq)

end UnionClosedBoundary.FiniteMask
