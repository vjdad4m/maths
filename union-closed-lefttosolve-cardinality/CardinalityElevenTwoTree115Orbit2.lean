import CardinalityElevenTwoTree115Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK115_2_0 : ∀ q∈elevenTwoWires115_2_0, orbitChoiceFast elevenTwoShape115 elevenTwoFix115_2 1036 q := by decide +kernel

theorem elevenTwoOrbitOK115_2 : ∀ q∈elevenTwoWires115_2, orbitChoiceValid elevenTwoShape115 elevenTwoFix115_2 1036 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape115 elevenTwoFix115_2 1036 q (by decide +kernel) (elevenTwoOrbitOK115_2_0 q hq)

end UnionClosedBoundary.FiniteMask
