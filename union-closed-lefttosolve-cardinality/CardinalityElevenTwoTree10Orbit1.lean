import CardinalityElevenTwoTree10Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK10_1_0 : ∀ q∈elevenTwoWires10_1_0, orbitChoiceFast elevenTwoShape10 elevenTwoFix10_1 193 q := by decide +kernel
private theorem elevenTwoOrbitOK10_1_1 : ∀ q∈elevenTwoWires10_1_1, orbitChoiceFast elevenTwoShape10 elevenTwoFix10_1 193 q := by decide +kernel
private theorem elevenTwoOrbitOK10_1_2 : ∀ q∈elevenTwoWires10_1_2, orbitChoiceFast elevenTwoShape10 elevenTwoFix10_1 193 q := by decide +kernel
private theorem elevenTwoOrbitOK10_1Suffix1 : ∀ q∈elevenTwoWires10_1Suffix1, orbitChoiceFast elevenTwoShape10 elevenTwoFix10_1 193 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape10 elevenTwoFix10_1 193 q) elevenTwoWires10_1_1 elevenTwoWires10_1_2 elevenTwoOrbitOK10_1_1 elevenTwoOrbitOK10_1_2
private theorem elevenTwoOrbitOK10_1Suffix0 : ∀ q∈elevenTwoWires10_1Suffix0, orbitChoiceFast elevenTwoShape10 elevenTwoFix10_1 193 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape10 elevenTwoFix10_1 193 q) elevenTwoWires10_1_0 elevenTwoWires10_1Suffix1 elevenTwoOrbitOK10_1_0 elevenTwoOrbitOK10_1Suffix1

theorem elevenTwoOrbitOK10_1 : ∀ q∈elevenTwoWires10_1, orbitChoiceValid elevenTwoShape10 elevenTwoFix10_1 193 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape10 elevenTwoFix10_1 193 q (by decide +kernel) (elevenTwoOrbitOK10_1Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
