import CardinalityElevenFourTree62Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourOrbitOK62_24_0 : ∀ q∈elevenFourWires62_24_0, orbitChoiceFast elevenFourShape62 elevenFourFix62_24 530 q := by decide +kernel

theorem elevenFourOrbitOK62_24 : ∀ q∈elevenFourWires62_24, orbitChoiceValid elevenFourShape62 elevenFourFix62_24 530 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourShape62 elevenFourFix62_24 530 q (by decide +kernel) (elevenFourOrbitOK62_24_0 q hq)

end UnionClosedBoundary.FiniteMask
