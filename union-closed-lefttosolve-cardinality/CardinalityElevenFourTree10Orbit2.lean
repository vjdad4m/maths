import CardinalityElevenFourTree10Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourOrbitOK10_2_0 : ∀ q∈elevenFourWires10_2_0, orbitChoiceFast elevenFourShape10 elevenFourFix10_2 193 q := by decide +kernel
private theorem elevenFourOrbitOK10_2_1 : ∀ q∈elevenFourWires10_2_1, orbitChoiceFast elevenFourShape10 elevenFourFix10_2 193 q := by decide +kernel
private theorem elevenFourOrbitOK10_2_2 : ∀ q∈elevenFourWires10_2_2, orbitChoiceFast elevenFourShape10 elevenFourFix10_2 193 q := by decide +kernel
private theorem elevenFourOrbitOK10_2_3 : ∀ q∈elevenFourWires10_2_3, orbitChoiceFast elevenFourShape10 elevenFourFix10_2 193 q := by decide +kernel
private theorem elevenFourOrbitOK10_2_4 : ∀ q∈elevenFourWires10_2_4, orbitChoiceFast elevenFourShape10 elevenFourFix10_2 193 q := by decide +kernel
private theorem elevenFourOrbitOK10_2Suffix3 : ∀ q∈elevenFourWires10_2Suffix3, orbitChoiceFast elevenFourShape10 elevenFourFix10_2 193 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape10 elevenFourFix10_2 193 q) elevenFourWires10_2_3 elevenFourWires10_2_4 elevenFourOrbitOK10_2_3 elevenFourOrbitOK10_2_4
private theorem elevenFourOrbitOK10_2Suffix2 : ∀ q∈elevenFourWires10_2Suffix2, orbitChoiceFast elevenFourShape10 elevenFourFix10_2 193 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape10 elevenFourFix10_2 193 q) elevenFourWires10_2_2 elevenFourWires10_2Suffix3 elevenFourOrbitOK10_2_2 elevenFourOrbitOK10_2Suffix3
private theorem elevenFourOrbitOK10_2Suffix1 : ∀ q∈elevenFourWires10_2Suffix1, orbitChoiceFast elevenFourShape10 elevenFourFix10_2 193 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape10 elevenFourFix10_2 193 q) elevenFourWires10_2_1 elevenFourWires10_2Suffix2 elevenFourOrbitOK10_2_1 elevenFourOrbitOK10_2Suffix2
private theorem elevenFourOrbitOK10_2Suffix0 : ∀ q∈elevenFourWires10_2Suffix0, orbitChoiceFast elevenFourShape10 elevenFourFix10_2 193 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape10 elevenFourFix10_2 193 q) elevenFourWires10_2_0 elevenFourWires10_2Suffix1 elevenFourOrbitOK10_2_0 elevenFourOrbitOK10_2Suffix1

theorem elevenFourOrbitOK10_2 : ∀ q∈elevenFourWires10_2, orbitChoiceValid elevenFourShape10 elevenFourFix10_2 193 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourShape10 elevenFourFix10_2 193 q (by decide +kernel) (elevenFourOrbitOK10_2Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
