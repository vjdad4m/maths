import CardinalityElevenThreeTree83Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK83_1_0 : ∀ q∈elevenThreeWires83_1_0, orbitChoiceFast elevenThreeShape83 elevenThreeFix83_1 400 q := by decide +kernel

theorem elevenThreeOrbitOK83_1 : ∀ q∈elevenThreeWires83_1, orbitChoiceValid elevenThreeShape83 elevenThreeFix83_1 400 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape83 elevenThreeFix83_1 400 q (by decide +kernel) (elevenThreeOrbitOK83_1_0 q hq)

end UnionClosedBoundary.FiniteMask
