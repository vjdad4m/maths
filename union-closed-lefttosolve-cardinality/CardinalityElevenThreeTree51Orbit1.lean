import CardinalityElevenThreeTree51Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK51_1_0 : ∀ q∈elevenThreeWires51_1_0, orbitChoiceFast elevenThreeShape51 elevenThreeFix51_1 1545 q := by decide +kernel

theorem elevenThreeOrbitOK51_1 : ∀ q∈elevenThreeWires51_1, orbitChoiceValid elevenThreeShape51 elevenThreeFix51_1 1545 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape51 elevenThreeFix51_1 1545 q (by decide +kernel) (elevenThreeOrbitOK51_1_0 q hq)

end UnionClosedBoundary.FiniteMask
