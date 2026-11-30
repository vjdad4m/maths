import CardinalityElevenThreeTree99Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK99_1_0 : ∀ q∈elevenThreeWires99_1_0, orbitChoiceFast elevenThreeShape99 elevenThreeFix99_1 1072 q := by decide +kernel

theorem elevenThreeOrbitOK99_1 : ∀ q∈elevenThreeWires99_1, orbitChoiceValid elevenThreeShape99 elevenThreeFix99_1 1072 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape99 elevenThreeFix99_1 1072 q (by decide +kernel) (elevenThreeOrbitOK99_1_0 q hq)

end UnionClosedBoundary.FiniteMask
