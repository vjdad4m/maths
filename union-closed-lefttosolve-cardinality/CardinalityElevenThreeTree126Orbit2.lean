import CardinalityElevenThreeTree126Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK126_2_0 : ∀ q∈elevenThreeWires126_2_0, orbitChoiceFast elevenThreeShape126 elevenThreeFix126_2 98 q := by decide +kernel

theorem elevenThreeOrbitOK126_2 : ∀ q∈elevenThreeWires126_2, orbitChoiceValid elevenThreeShape126 elevenThreeFix126_2 98 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape126 elevenThreeFix126_2 98 q (by decide +kernel) (elevenThreeOrbitOK126_2_0 q hq)

end UnionClosedBoundary.FiniteMask
