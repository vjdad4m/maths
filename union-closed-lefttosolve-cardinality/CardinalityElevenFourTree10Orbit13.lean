import CardinalityElevenFourTree10Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourOrbitOK10_13_0 : ∀ q∈elevenFourWires10_13_0, orbitChoiceFast elevenFourShape10 elevenFourFix10_13 837 q := by decide +kernel
private theorem elevenFourOrbitOK10_13_1 : ∀ q∈elevenFourWires10_13_1, orbitChoiceFast elevenFourShape10 elevenFourFix10_13 837 q := by decide +kernel
private theorem elevenFourOrbitOK10_13_2 : ∀ q∈elevenFourWires10_13_2, orbitChoiceFast elevenFourShape10 elevenFourFix10_13 837 q := by decide +kernel
private theorem elevenFourOrbitOK10_13Suffix1 : ∀ q∈elevenFourWires10_13Suffix1, orbitChoiceFast elevenFourShape10 elevenFourFix10_13 837 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape10 elevenFourFix10_13 837 q) elevenFourWires10_13_1 elevenFourWires10_13_2 elevenFourOrbitOK10_13_1 elevenFourOrbitOK10_13_2
private theorem elevenFourOrbitOK10_13Suffix0 : ∀ q∈elevenFourWires10_13Suffix0, orbitChoiceFast elevenFourShape10 elevenFourFix10_13 837 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape10 elevenFourFix10_13 837 q) elevenFourWires10_13_0 elevenFourWires10_13Suffix1 elevenFourOrbitOK10_13_0 elevenFourOrbitOK10_13Suffix1

theorem elevenFourOrbitOK10_13 : ∀ q∈elevenFourWires10_13, orbitChoiceValid elevenFourShape10 elevenFourFix10_13 837 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourShape10 elevenFourFix10_13 837 q (by decide +kernel) (elevenFourOrbitOK10_13Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
