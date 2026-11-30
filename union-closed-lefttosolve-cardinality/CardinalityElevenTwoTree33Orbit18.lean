import CardinalityElevenTwoTree33Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK33_18_0 : ∀ q∈elevenTwoWires33_18_0, orbitChoiceFast elevenTwoShape33 elevenTwoFix33_18 688 q := by decide +kernel

theorem elevenTwoOrbitOK33_18 : ∀ q∈elevenTwoWires33_18, orbitChoiceValid elevenTwoShape33 elevenTwoFix33_18 688 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape33 elevenTwoFix33_18 688 q (by decide +kernel) (elevenTwoOrbitOK33_18_0 q hq)

end UnionClosedBoundary.FiniteMask
