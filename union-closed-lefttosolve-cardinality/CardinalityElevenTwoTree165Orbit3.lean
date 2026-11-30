import CardinalityElevenTwoTree165Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK165_3_0 : ∀ q∈elevenTwoWires165_3_0, orbitChoiceFast elevenTwoShape165 elevenTwoFix165_3 408 q := by decide +kernel

theorem elevenTwoOrbitOK165_3 : ∀ q∈elevenTwoWires165_3, orbitChoiceValid elevenTwoShape165 elevenTwoFix165_3 408 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape165 elevenTwoFix165_3 408 q (by decide +kernel) (elevenTwoOrbitOK165_3_0 q hq)

end UnionClosedBoundary.FiniteMask
