import CardinalityElevenFourTree10Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourOrbitOK10_11_0 : ∀ q∈elevenFourWires10_11_0, orbitChoiceFast elevenFourShape10 elevenFourFix10_11 836 q := by decide +kernel
private theorem elevenFourOrbitOK10_11_1 : ∀ q∈elevenFourWires10_11_1, orbitChoiceFast elevenFourShape10 elevenFourFix10_11 836 q := by decide +kernel
private theorem elevenFourOrbitOK10_11Suffix0 : ∀ q∈elevenFourWires10_11Suffix0, orbitChoiceFast elevenFourShape10 elevenFourFix10_11 836 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape10 elevenFourFix10_11 836 q) elevenFourWires10_11_0 elevenFourWires10_11_1 elevenFourOrbitOK10_11_0 elevenFourOrbitOK10_11_1

theorem elevenFourOrbitOK10_11 : ∀ q∈elevenFourWires10_11, orbitChoiceValid elevenFourShape10 elevenFourFix10_11 836 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourShape10 elevenFourFix10_11 836 q (by decide +kernel) (elevenFourOrbitOK10_11Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
