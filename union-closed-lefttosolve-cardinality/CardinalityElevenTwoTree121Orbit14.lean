import CardinalityElevenTwoTree121Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK121_14_0 : ∀ q∈elevenTwoWires121_14_0, orbitChoiceFast elevenTwoShape121 elevenTwoFix121_14 1556 q := by decide +kernel

theorem elevenTwoOrbitOK121_14 : ∀ q∈elevenTwoWires121_14, orbitChoiceValid elevenTwoShape121 elevenTwoFix121_14 1556 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape121 elevenTwoFix121_14 1556 q (by decide +kernel) (elevenTwoOrbitOK121_14_0 q hq)

end UnionClosedBoundary.FiniteMask
