import CardinalityElevenFourTree10Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourOrbitOK10_14_0 : ∀ q∈elevenFourWires10_14_0, orbitChoiceFast elevenFourShape10 elevenFourFix10_14 261 q := by decide +kernel
private theorem elevenFourOrbitOK10_14_1 : ∀ q∈elevenFourWires10_14_1, orbitChoiceFast elevenFourShape10 elevenFourFix10_14 261 q := by decide +kernel
private theorem elevenFourOrbitOK10_14Suffix0 : ∀ q∈elevenFourWires10_14Suffix0, orbitChoiceFast elevenFourShape10 elevenFourFix10_14 261 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape10 elevenFourFix10_14 261 q) elevenFourWires10_14_0 elevenFourWires10_14_1 elevenFourOrbitOK10_14_0 elevenFourOrbitOK10_14_1

theorem elevenFourOrbitOK10_14 : ∀ q∈elevenFourWires10_14, orbitChoiceValid elevenFourShape10 elevenFourFix10_14 261 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourShape10 elevenFourFix10_14 261 q (by decide +kernel) (elevenFourOrbitOK10_14Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
