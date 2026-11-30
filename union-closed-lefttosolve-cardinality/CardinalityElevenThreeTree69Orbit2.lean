import CardinalityElevenThreeTree69Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK69_2_0 : ∀ q∈elevenThreeWires69_2_0, orbitChoiceFast elevenThreeShape69 elevenThreeFix69_2 1545 q := by decide +kernel

theorem elevenThreeOrbitOK69_2 : ∀ q∈elevenThreeWires69_2, orbitChoiceValid elevenThreeShape69 elevenThreeFix69_2 1545 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape69 elevenThreeFix69_2 1545 q (by decide +kernel) (elevenThreeOrbitOK69_2_0 q hq)

end UnionClosedBoundary.FiniteMask
