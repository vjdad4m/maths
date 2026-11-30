import CardinalityElevenFourTree10Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourOrbitOK10_12_0 : ∀ q∈elevenFourWires10_12_0, orbitChoiceFast elevenFourShape10 elevenFourFix10_12 321 q := by decide +kernel
private theorem elevenFourOrbitOK10_12_1 : ∀ q∈elevenFourWires10_12_1, orbitChoiceFast elevenFourShape10 elevenFourFix10_12 321 q := by decide +kernel
private theorem elevenFourOrbitOK10_12Suffix0 : ∀ q∈elevenFourWires10_12Suffix0, orbitChoiceFast elevenFourShape10 elevenFourFix10_12 321 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape10 elevenFourFix10_12 321 q) elevenFourWires10_12_0 elevenFourWires10_12_1 elevenFourOrbitOK10_12_0 elevenFourOrbitOK10_12_1

theorem elevenFourOrbitOK10_12 : ∀ q∈elevenFourWires10_12, orbitChoiceValid elevenFourShape10 elevenFourFix10_12 321 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourShape10 elevenFourFix10_12 321 q (by decide +kernel) (elevenFourOrbitOK10_12Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
