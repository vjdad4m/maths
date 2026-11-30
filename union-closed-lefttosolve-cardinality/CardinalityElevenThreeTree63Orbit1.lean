import CardinalityElevenThreeTree63Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK63_1_0 : ∀ q∈elevenThreeWires63_1_0, orbitChoiceFast elevenThreeShape63 elevenThreeFix63_1 1033 q := by decide +kernel

theorem elevenThreeOrbitOK63_1 : ∀ q∈elevenThreeWires63_1, orbitChoiceValid elevenThreeShape63 elevenThreeFix63_1 1033 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape63 elevenThreeFix63_1 1033 q (by decide +kernel) (elevenThreeOrbitOK63_1_0 q hq)

end UnionClosedBoundary.FiniteMask
