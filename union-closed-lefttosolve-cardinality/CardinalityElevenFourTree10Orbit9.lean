import CardinalityElevenFourTree10Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourOrbitOK10_9_0 : ∀ q∈elevenFourWires10_9_0, orbitChoiceFast elevenFourShape10 elevenFourFix10_9 325 q := by decide +kernel
private theorem elevenFourOrbitOK10_9_1 : ∀ q∈elevenFourWires10_9_1, orbitChoiceFast elevenFourShape10 elevenFourFix10_9 325 q := by decide +kernel
private theorem elevenFourOrbitOK10_9_2 : ∀ q∈elevenFourWires10_9_2, orbitChoiceFast elevenFourShape10 elevenFourFix10_9 325 q := by decide +kernel
private theorem elevenFourOrbitOK10_9Suffix1 : ∀ q∈elevenFourWires10_9Suffix1, orbitChoiceFast elevenFourShape10 elevenFourFix10_9 325 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape10 elevenFourFix10_9 325 q) elevenFourWires10_9_1 elevenFourWires10_9_2 elevenFourOrbitOK10_9_1 elevenFourOrbitOK10_9_2
private theorem elevenFourOrbitOK10_9Suffix0 : ∀ q∈elevenFourWires10_9Suffix0, orbitChoiceFast elevenFourShape10 elevenFourFix10_9 325 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape10 elevenFourFix10_9 325 q) elevenFourWires10_9_0 elevenFourWires10_9Suffix1 elevenFourOrbitOK10_9_0 elevenFourOrbitOK10_9Suffix1

theorem elevenFourOrbitOK10_9 : ∀ q∈elevenFourWires10_9, orbitChoiceValid elevenFourShape10 elevenFourFix10_9 325 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourShape10 elevenFourFix10_9 325 q (by decide +kernel) (elevenFourOrbitOK10_9Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
