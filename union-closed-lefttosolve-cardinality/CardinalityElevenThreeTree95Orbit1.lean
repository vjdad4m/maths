import CardinalityElevenThreeTree95Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK95_1_0 : ∀ q∈elevenThreeWires95_1_0, orbitChoiceFast elevenThreeShape95 elevenThreeFix95_1 1552 q := by decide +kernel

theorem elevenThreeOrbitOK95_1 : ∀ q∈elevenThreeWires95_1, orbitChoiceValid elevenThreeShape95 elevenThreeFix95_1 1552 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape95 elevenThreeFix95_1 1552 q (by decide +kernel) (elevenThreeOrbitOK95_1_0 q hq)

end UnionClosedBoundary.FiniteMask
