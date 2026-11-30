import CardinalityElevenThreeTree69Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK69_5_0 : ∀ q∈elevenThreeWires69_5_0, orbitChoiceFast elevenThreeShape69 elevenThreeFix69_5 57 q := by decide +kernel

theorem elevenThreeOrbitOK69_5 : ∀ q∈elevenThreeWires69_5, orbitChoiceValid elevenThreeShape69 elevenThreeFix69_5 57 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape69 elevenThreeFix69_5 57 q (by decide +kernel) (elevenThreeOrbitOK69_5_0 q hq)

end UnionClosedBoundary.FiniteMask
