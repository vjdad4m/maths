import CardinalityElevenTwoTree116Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK116_1_0 : ∀ q∈elevenTwoWires116_1_0, orbitChoiceFast elevenTwoShape116 elevenTwoFix116_1 13 q := by decide +kernel

theorem elevenTwoOrbitOK116_1 : ∀ q∈elevenTwoWires116_1, orbitChoiceValid elevenTwoShape116 elevenTwoFix116_1 13 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape116 elevenTwoFix116_1 13 q (by decide +kernel) (elevenTwoOrbitOK116_1_0 q hq)

end UnionClosedBoundary.FiniteMask
