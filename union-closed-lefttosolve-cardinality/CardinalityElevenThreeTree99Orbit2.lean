import CardinalityElevenThreeTree99Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK99_2_0 : ∀ q∈elevenThreeWires99_2_0, orbitChoiceFast elevenThreeShape99 elevenThreeFix99_2 52 q := by decide +kernel

theorem elevenThreeOrbitOK99_2 : ∀ q∈elevenThreeWires99_2, orbitChoiceValid elevenThreeShape99 elevenThreeFix99_2 52 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape99 elevenThreeFix99_2 52 q (by decide +kernel) (elevenThreeOrbitOK99_2_0 q hq)

end UnionClosedBoundary.FiniteMask
