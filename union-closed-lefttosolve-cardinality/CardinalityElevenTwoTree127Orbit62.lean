import CardinalityElevenTwoTree127Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK127_62_0 : ∀ q∈elevenTwoWires127_62_0, orbitChoiceFast elevenTwoShape127 elevenTwoFix127_62 169 q := by decide +kernel

theorem elevenTwoOrbitOK127_62 : ∀ q∈elevenTwoWires127_62, orbitChoiceValid elevenTwoShape127 elevenTwoFix127_62 169 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape127 elevenTwoFix127_62 169 q (by decide +kernel) (elevenTwoOrbitOK127_62_0 q hq)

end UnionClosedBoundary.FiniteMask
