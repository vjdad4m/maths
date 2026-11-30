import CardinalityElevenThreeTree130Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK130_1_0 : ∀ q∈elevenThreeWires130_1_0, orbitChoiceFast elevenThreeShape130 elevenThreeFix130_1 200 q := by decide +kernel

theorem elevenThreeOrbitOK130_1 : ∀ q∈elevenThreeWires130_1, orbitChoiceValid elevenThreeShape130 elevenThreeFix130_1 200 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape130 elevenThreeFix130_1 200 q (by decide +kernel) (elevenThreeOrbitOK130_1_0 q hq)

end UnionClosedBoundary.FiniteMask
