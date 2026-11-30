import CardinalityElevenTwoTree10Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK10_2_0 : ∀ q∈elevenTwoWires10_2_0, orbitChoiceFast elevenTwoShape10 elevenTwoFix10_2 449 q := by decide +kernel
private theorem elevenTwoOrbitOK10_2_1 : ∀ q∈elevenTwoWires10_2_1, orbitChoiceFast elevenTwoShape10 elevenTwoFix10_2 449 q := by decide +kernel
private theorem elevenTwoOrbitOK10_2_2 : ∀ q∈elevenTwoWires10_2_2, orbitChoiceFast elevenTwoShape10 elevenTwoFix10_2 449 q := by decide +kernel
private theorem elevenTwoOrbitOK10_2Suffix1 : ∀ q∈elevenTwoWires10_2Suffix1, orbitChoiceFast elevenTwoShape10 elevenTwoFix10_2 449 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape10 elevenTwoFix10_2 449 q) elevenTwoWires10_2_1 elevenTwoWires10_2_2 elevenTwoOrbitOK10_2_1 elevenTwoOrbitOK10_2_2
private theorem elevenTwoOrbitOK10_2Suffix0 : ∀ q∈elevenTwoWires10_2Suffix0, orbitChoiceFast elevenTwoShape10 elevenTwoFix10_2 449 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape10 elevenTwoFix10_2 449 q) elevenTwoWires10_2_0 elevenTwoWires10_2Suffix1 elevenTwoOrbitOK10_2_0 elevenTwoOrbitOK10_2Suffix1

theorem elevenTwoOrbitOK10_2 : ∀ q∈elevenTwoWires10_2, orbitChoiceValid elevenTwoShape10 elevenTwoFix10_2 449 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape10 elevenTwoFix10_2 449 q (by decide +kernel) (elevenTwoOrbitOK10_2Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
