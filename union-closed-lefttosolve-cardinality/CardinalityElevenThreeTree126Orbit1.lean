import CardinalityElevenThreeTree126Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK126_1_0 : ∀ q∈elevenThreeWires126_1_0, orbitChoiceFast elevenThreeShape126 elevenThreeFix126_1 104 q := by decide +kernel

theorem elevenThreeOrbitOK126_1 : ∀ q∈elevenThreeWires126_1, orbitChoiceValid elevenThreeShape126 elevenThreeFix126_1 104 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape126 elevenThreeFix126_1 104 q (by decide +kernel) (elevenThreeOrbitOK126_1_0 q hq)

end UnionClosedBoundary.FiniteMask
