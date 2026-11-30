import CardinalityElevenThreeTree109Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK109_5_0 : ∀ q∈elevenThreeWires109_5_0, orbitChoiceFast elevenThreeShape109 elevenThreeFix109_5 228 q := by decide +kernel

theorem elevenThreeOrbitOK109_5 : ∀ q∈elevenThreeWires109_5, orbitChoiceValid elevenThreeShape109 elevenThreeFix109_5 228 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape109 elevenThreeFix109_5 228 q (by decide +kernel) (elevenThreeOrbitOK109_5_0 q hq)

end UnionClosedBoundary.FiniteMask
