import CardinalityElevenTwoTree115Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK115_1_0 : ∀ q∈elevenTwoWires115_1_0, orbitChoiceFast elevenTwoShape115 elevenTwoFix115_1 13 q := by decide +kernel

theorem elevenTwoOrbitOK115_1 : ∀ q∈elevenTwoWires115_1, orbitChoiceValid elevenTwoShape115 elevenTwoFix115_1 13 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape115 elevenTwoFix115_1 13 q (by decide +kernel) (elevenTwoOrbitOK115_1_0 q hq)

end UnionClosedBoundary.FiniteMask
