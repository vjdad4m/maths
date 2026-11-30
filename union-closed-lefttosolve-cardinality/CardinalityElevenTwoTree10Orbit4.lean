import CardinalityElevenTwoTree10Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK10_4_0 : ∀ q∈elevenTwoWires10_4_0, orbitChoiceFast elevenTwoShape10 elevenTwoFix10_4 204 q := by decide +kernel
private theorem elevenTwoOrbitOK10_4_1 : ∀ q∈elevenTwoWires10_4_1, orbitChoiceFast elevenTwoShape10 elevenTwoFix10_4 204 q := by decide +kernel
private theorem elevenTwoOrbitOK10_4Suffix0 : ∀ q∈elevenTwoWires10_4Suffix0, orbitChoiceFast elevenTwoShape10 elevenTwoFix10_4 204 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape10 elevenTwoFix10_4 204 q) elevenTwoWires10_4_0 elevenTwoWires10_4_1 elevenTwoOrbitOK10_4_0 elevenTwoOrbitOK10_4_1

theorem elevenTwoOrbitOK10_4 : ∀ q∈elevenTwoWires10_4, orbitChoiceValid elevenTwoShape10 elevenTwoFix10_4 204 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape10 elevenTwoFix10_4 204 q (by decide +kernel) (elevenTwoOrbitOK10_4Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
