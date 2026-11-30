import CardinalityElevenFourTree10Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourOrbitOK10_4_0 : ∀ q∈elevenFourWires10_4_0, orbitChoiceFast elevenFourShape10 elevenFourFix10_4 67 q := by decide +kernel
private theorem elevenFourOrbitOK10_4_1 : ∀ q∈elevenFourWires10_4_1, orbitChoiceFast elevenFourShape10 elevenFourFix10_4 67 q := by decide +kernel
private theorem elevenFourOrbitOK10_4_2 : ∀ q∈elevenFourWires10_4_2, orbitChoiceFast elevenFourShape10 elevenFourFix10_4 67 q := by decide +kernel
private theorem elevenFourOrbitOK10_4_3 : ∀ q∈elevenFourWires10_4_3, orbitChoiceFast elevenFourShape10 elevenFourFix10_4 67 q := by decide +kernel
private theorem elevenFourOrbitOK10_4Suffix2 : ∀ q∈elevenFourWires10_4Suffix2, orbitChoiceFast elevenFourShape10 elevenFourFix10_4 67 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape10 elevenFourFix10_4 67 q) elevenFourWires10_4_2 elevenFourWires10_4_3 elevenFourOrbitOK10_4_2 elevenFourOrbitOK10_4_3
private theorem elevenFourOrbitOK10_4Suffix1 : ∀ q∈elevenFourWires10_4Suffix1, orbitChoiceFast elevenFourShape10 elevenFourFix10_4 67 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape10 elevenFourFix10_4 67 q) elevenFourWires10_4_1 elevenFourWires10_4Suffix2 elevenFourOrbitOK10_4_1 elevenFourOrbitOK10_4Suffix2
private theorem elevenFourOrbitOK10_4Suffix0 : ∀ q∈elevenFourWires10_4Suffix0, orbitChoiceFast elevenFourShape10 elevenFourFix10_4 67 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape10 elevenFourFix10_4 67 q) elevenFourWires10_4_0 elevenFourWires10_4Suffix1 elevenFourOrbitOK10_4_0 elevenFourOrbitOK10_4Suffix1

theorem elevenFourOrbitOK10_4 : ∀ q∈elevenFourWires10_4, orbitChoiceValid elevenFourShape10 elevenFourFix10_4 67 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourShape10 elevenFourFix10_4 67 q (by decide +kernel) (elevenFourOrbitOK10_4Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
