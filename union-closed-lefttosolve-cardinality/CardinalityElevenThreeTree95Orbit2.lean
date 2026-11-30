import CardinalityElevenThreeTree95Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK95_2_0 : ∀ q∈elevenThreeWires95_2_0, orbitChoiceFast elevenThreeShape95 elevenThreeFix95_2 400 q := by decide +kernel

theorem elevenThreeOrbitOK95_2 : ∀ q∈elevenThreeWires95_2, orbitChoiceValid elevenThreeShape95 elevenThreeFix95_2 400 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape95 elevenThreeFix95_2 400 q (by decide +kernel) (elevenThreeOrbitOK95_2_0 q hq)

end UnionClosedBoundary.FiniteMask
