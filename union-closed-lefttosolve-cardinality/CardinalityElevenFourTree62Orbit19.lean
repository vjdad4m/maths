import CardinalityElevenFourTree62Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourOrbitOK62_19_0 : ∀ q∈elevenFourWires62_19_0, orbitChoiceFast elevenFourShape62 elevenFourFix62_19 664 q := by decide +kernel

theorem elevenFourOrbitOK62_19 : ∀ q∈elevenFourWires62_19, orbitChoiceValid elevenFourShape62 elevenFourFix62_19 664 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourShape62 elevenFourFix62_19 664 q (by decide +kernel) (elevenFourOrbitOK62_19_0 q hq)

end UnionClosedBoundary.FiniteMask
