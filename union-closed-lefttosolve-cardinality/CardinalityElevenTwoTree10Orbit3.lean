import CardinalityElevenTwoTree10Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK10_3_0 : ∀ q∈elevenTwoWires10_3_0, orbitChoiceFast elevenTwoShape10 elevenTwoFix10_3 448 q := by decide +kernel
private theorem elevenTwoOrbitOK10_3_1 : ∀ q∈elevenTwoWires10_3_1, orbitChoiceFast elevenTwoShape10 elevenTwoFix10_3 448 q := by decide +kernel
private theorem elevenTwoOrbitOK10_3Suffix0 : ∀ q∈elevenTwoWires10_3Suffix0, orbitChoiceFast elevenTwoShape10 elevenTwoFix10_3 448 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape10 elevenTwoFix10_3 448 q) elevenTwoWires10_3_0 elevenTwoWires10_3_1 elevenTwoOrbitOK10_3_0 elevenTwoOrbitOK10_3_1

theorem elevenTwoOrbitOK10_3 : ∀ q∈elevenTwoWires10_3, orbitChoiceValid elevenTwoShape10 elevenTwoFix10_3 448 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape10 elevenTwoFix10_3 448 q (by decide +kernel) (elevenTwoOrbitOK10_3Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
