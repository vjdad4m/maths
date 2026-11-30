import CardinalityElevenThreeTree109Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK109_4_0 : ∀ q∈elevenThreeWires109_4_0, orbitChoiceFast elevenThreeShape109 elevenThreeFix109_4 1572 q := by decide +kernel

theorem elevenThreeOrbitOK109_4 : ∀ q∈elevenThreeWires109_4, orbitChoiceValid elevenThreeShape109 elevenThreeFix109_4 1572 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape109 elevenThreeFix109_4 1572 q (by decide +kernel) (elevenThreeOrbitOK109_4_0 q hq)

end UnionClosedBoundary.FiniteMask
