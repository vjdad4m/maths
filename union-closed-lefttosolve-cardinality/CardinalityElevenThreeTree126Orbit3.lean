import CardinalityElevenThreeTree126Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK126_3_0 : ∀ q∈elevenThreeWires126_3_0, orbitChoiceFast elevenThreeShape126 elevenThreeFix126_3 1632 q := by decide +kernel

theorem elevenThreeOrbitOK126_3 : ∀ q∈elevenThreeWires126_3, orbitChoiceValid elevenThreeShape126 elevenThreeFix126_3 1632 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape126 elevenThreeFix126_3 1632 q (by decide +kernel) (elevenThreeOrbitOK126_3_0 q hq)

end UnionClosedBoundary.FiniteMask
