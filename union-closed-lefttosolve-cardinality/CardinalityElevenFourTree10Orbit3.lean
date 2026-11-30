import CardinalityElevenFourTree10Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourOrbitOK10_3_0 : ∀ q∈elevenFourWires10_3_0, orbitChoiceFast elevenFourShape10 elevenFourFix10_3 449 q := by decide +kernel
private theorem elevenFourOrbitOK10_3_1 : ∀ q∈elevenFourWires10_3_1, orbitChoiceFast elevenFourShape10 elevenFourFix10_3 449 q := by decide +kernel
private theorem elevenFourOrbitOK10_3_2 : ∀ q∈elevenFourWires10_3_2, orbitChoiceFast elevenFourShape10 elevenFourFix10_3 449 q := by decide +kernel
private theorem elevenFourOrbitOK10_3_3 : ∀ q∈elevenFourWires10_3_3, orbitChoiceFast elevenFourShape10 elevenFourFix10_3 449 q := by decide +kernel
private theorem elevenFourOrbitOK10_3_4 : ∀ q∈elevenFourWires10_3_4, orbitChoiceFast elevenFourShape10 elevenFourFix10_3 449 q := by decide +kernel
private theorem elevenFourOrbitOK10_3Suffix3 : ∀ q∈elevenFourWires10_3Suffix3, orbitChoiceFast elevenFourShape10 elevenFourFix10_3 449 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape10 elevenFourFix10_3 449 q) elevenFourWires10_3_3 elevenFourWires10_3_4 elevenFourOrbitOK10_3_3 elevenFourOrbitOK10_3_4
private theorem elevenFourOrbitOK10_3Suffix2 : ∀ q∈elevenFourWires10_3Suffix2, orbitChoiceFast elevenFourShape10 elevenFourFix10_3 449 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape10 elevenFourFix10_3 449 q) elevenFourWires10_3_2 elevenFourWires10_3Suffix3 elevenFourOrbitOK10_3_2 elevenFourOrbitOK10_3Suffix3
private theorem elevenFourOrbitOK10_3Suffix1 : ∀ q∈elevenFourWires10_3Suffix1, orbitChoiceFast elevenFourShape10 elevenFourFix10_3 449 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape10 elevenFourFix10_3 449 q) elevenFourWires10_3_1 elevenFourWires10_3Suffix2 elevenFourOrbitOK10_3_1 elevenFourOrbitOK10_3Suffix2
private theorem elevenFourOrbitOK10_3Suffix0 : ∀ q∈elevenFourWires10_3Suffix0, orbitChoiceFast elevenFourShape10 elevenFourFix10_3 449 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape10 elevenFourFix10_3 449 q) elevenFourWires10_3_0 elevenFourWires10_3Suffix1 elevenFourOrbitOK10_3_0 elevenFourOrbitOK10_3Suffix1

theorem elevenFourOrbitOK10_3 : ∀ q∈elevenFourWires10_3, orbitChoiceValid elevenFourShape10 elevenFourFix10_3 449 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourShape10 elevenFourFix10_3 449 q (by decide +kernel) (elevenFourOrbitOK10_3Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
