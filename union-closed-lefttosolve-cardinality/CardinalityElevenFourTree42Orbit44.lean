import CardinalityElevenFourTree42Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourOrbitOK42_44_0 : ∀ q∈elevenFourWires42_44_0, orbitChoiceFast elevenFourShape42 elevenFourFix42_44 208 q := by decide +kernel

theorem elevenFourOrbitOK42_44 : ∀ q∈elevenFourWires42_44, orbitChoiceValid elevenFourShape42 elevenFourFix42_44 208 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourShape42 elevenFourFix42_44 208 q (by decide +kernel) (elevenFourOrbitOK42_44_0 q hq)

end UnionClosedBoundary.FiniteMask
