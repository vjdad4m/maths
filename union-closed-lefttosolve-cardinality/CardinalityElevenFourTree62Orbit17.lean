import CardinalityElevenFourTree62Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourOrbitOK62_17_0 : ∀ q∈elevenFourWires62_17_0, orbitChoiceFast elevenFourShape62 elevenFourFix62_17 656 q := by decide +kernel

theorem elevenFourOrbitOK62_17 : ∀ q∈elevenFourWires62_17, orbitChoiceValid elevenFourShape62 elevenFourFix62_17 656 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourShape62 elevenFourFix62_17 656 q (by decide +kernel) (elevenFourOrbitOK62_17_0 q hq)

end UnionClosedBoundary.FiniteMask
