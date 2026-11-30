import CardinalityElevenFourTree10Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourOrbitOK10_1_0 : ∀ q∈elevenFourWires10_1_0, orbitChoiceFast elevenFourShape10 elevenFourFix10_1 195 q := by decide +kernel
private theorem elevenFourOrbitOK10_1_1 : ∀ q∈elevenFourWires10_1_1, orbitChoiceFast elevenFourShape10 elevenFourFix10_1 195 q := by decide +kernel
private theorem elevenFourOrbitOK10_1_2 : ∀ q∈elevenFourWires10_1_2, orbitChoiceFast elevenFourShape10 elevenFourFix10_1 195 q := by decide +kernel
private theorem elevenFourOrbitOK10_1_3 : ∀ q∈elevenFourWires10_1_3, orbitChoiceFast elevenFourShape10 elevenFourFix10_1 195 q := by decide +kernel
private theorem elevenFourOrbitOK10_1_4 : ∀ q∈elevenFourWires10_1_4, orbitChoiceFast elevenFourShape10 elevenFourFix10_1 195 q := by decide +kernel
private theorem elevenFourOrbitOK10_1_5 : ∀ q∈elevenFourWires10_1_5, orbitChoiceFast elevenFourShape10 elevenFourFix10_1 195 q := by decide +kernel
private theorem elevenFourOrbitOK10_1_6 : ∀ q∈elevenFourWires10_1_6, orbitChoiceFast elevenFourShape10 elevenFourFix10_1 195 q := by decide +kernel
private theorem elevenFourOrbitOK10_1_7 : ∀ q∈elevenFourWires10_1_7, orbitChoiceFast elevenFourShape10 elevenFourFix10_1 195 q := by decide +kernel
private theorem elevenFourOrbitOK10_1Suffix6 : ∀ q∈elevenFourWires10_1Suffix6, orbitChoiceFast elevenFourShape10 elevenFourFix10_1 195 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape10 elevenFourFix10_1 195 q) elevenFourWires10_1_6 elevenFourWires10_1_7 elevenFourOrbitOK10_1_6 elevenFourOrbitOK10_1_7
private theorem elevenFourOrbitOK10_1Suffix5 : ∀ q∈elevenFourWires10_1Suffix5, orbitChoiceFast elevenFourShape10 elevenFourFix10_1 195 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape10 elevenFourFix10_1 195 q) elevenFourWires10_1_5 elevenFourWires10_1Suffix6 elevenFourOrbitOK10_1_5 elevenFourOrbitOK10_1Suffix6
private theorem elevenFourOrbitOK10_1Suffix4 : ∀ q∈elevenFourWires10_1Suffix4, orbitChoiceFast elevenFourShape10 elevenFourFix10_1 195 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape10 elevenFourFix10_1 195 q) elevenFourWires10_1_4 elevenFourWires10_1Suffix5 elevenFourOrbitOK10_1_4 elevenFourOrbitOK10_1Suffix5
private theorem elevenFourOrbitOK10_1Suffix3 : ∀ q∈elevenFourWires10_1Suffix3, orbitChoiceFast elevenFourShape10 elevenFourFix10_1 195 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape10 elevenFourFix10_1 195 q) elevenFourWires10_1_3 elevenFourWires10_1Suffix4 elevenFourOrbitOK10_1_3 elevenFourOrbitOK10_1Suffix4
private theorem elevenFourOrbitOK10_1Suffix2 : ∀ q∈elevenFourWires10_1Suffix2, orbitChoiceFast elevenFourShape10 elevenFourFix10_1 195 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape10 elevenFourFix10_1 195 q) elevenFourWires10_1_2 elevenFourWires10_1Suffix3 elevenFourOrbitOK10_1_2 elevenFourOrbitOK10_1Suffix3
private theorem elevenFourOrbitOK10_1Suffix1 : ∀ q∈elevenFourWires10_1Suffix1, orbitChoiceFast elevenFourShape10 elevenFourFix10_1 195 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape10 elevenFourFix10_1 195 q) elevenFourWires10_1_1 elevenFourWires10_1Suffix2 elevenFourOrbitOK10_1_1 elevenFourOrbitOK10_1Suffix2
private theorem elevenFourOrbitOK10_1Suffix0 : ∀ q∈elevenFourWires10_1Suffix0, orbitChoiceFast elevenFourShape10 elevenFourFix10_1 195 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape10 elevenFourFix10_1 195 q) elevenFourWires10_1_0 elevenFourWires10_1Suffix1 elevenFourOrbitOK10_1_0 elevenFourOrbitOK10_1Suffix1

theorem elevenFourOrbitOK10_1 : ∀ q∈elevenFourWires10_1, orbitChoiceValid elevenFourShape10 elevenFourFix10_1 195 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourShape10 elevenFourFix10_1 195 q (by decide +kernel) (elevenFourOrbitOK10_1Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
