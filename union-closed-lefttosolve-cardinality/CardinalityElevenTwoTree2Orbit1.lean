import CardinalityElevenTwoTree2Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK2_1_0 : ∀ q∈elevenTwoWires2_1_0, orbitChoiceFast elevenTwoShape2 elevenTwoFix2_1 769 q := by decide +kernel

theorem elevenTwoOrbitOK2_1 : ∀ q∈elevenTwoWires2_1, orbitChoiceValid elevenTwoShape2 elevenTwoFix2_1 769 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape2 elevenTwoFix2_1 769 q (by decide +kernel) (elevenTwoOrbitOK2_1_0 q hq)

end UnionClosedBoundary.FiniteMask
