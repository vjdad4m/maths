import CardinalityElevenThreeTree109Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK109_3_0 : ∀ q∈elevenThreeWires109_3_0, orbitChoiceFast elevenThreeShape109 elevenThreeFix109_3 37 q := by decide +kernel

theorem elevenThreeOrbitOK109_3 : ∀ q∈elevenThreeWires109_3, orbitChoiceValid elevenThreeShape109 elevenThreeFix109_3 37 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape109 elevenThreeFix109_3 37 q (by decide +kernel) (elevenThreeOrbitOK109_3_0 q hq)

end UnionClosedBoundary.FiniteMask
