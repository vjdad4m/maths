import CardinalityElevenFourTree10Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourOrbitOK10_10_0 : ∀ q∈elevenFourWires10_10_0, orbitChoiceFast elevenFourShape10 elevenFourFix10_10 324 q := by decide +kernel
private theorem elevenFourOrbitOK10_10_1 : ∀ q∈elevenFourWires10_10_1, orbitChoiceFast elevenFourShape10 elevenFourFix10_10 324 q := by decide +kernel
private theorem elevenFourOrbitOK10_10Suffix0 : ∀ q∈elevenFourWires10_10Suffix0, orbitChoiceFast elevenFourShape10 elevenFourFix10_10 324 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape10 elevenFourFix10_10 324 q) elevenFourWires10_10_0 elevenFourWires10_10_1 elevenFourOrbitOK10_10_0 elevenFourOrbitOK10_10_1

theorem elevenFourOrbitOK10_10 : ∀ q∈elevenFourWires10_10, orbitChoiceValid elevenFourShape10 elevenFourFix10_10 324 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourShape10 elevenFourFix10_10 324 q (by decide +kernel) (elevenFourOrbitOK10_10Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
