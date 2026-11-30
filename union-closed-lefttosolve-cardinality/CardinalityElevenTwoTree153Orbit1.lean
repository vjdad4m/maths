import CardinalityElevenTwoTree153Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK153_1_0 : ∀ q∈elevenTwoWires153_1_0, orbitChoiceFast elevenTwoShape153 elevenTwoFix153_1 392 q := by decide +kernel
private theorem elevenTwoOrbitOK153_1_1 : ∀ q∈elevenTwoWires153_1_1, orbitChoiceFast elevenTwoShape153 elevenTwoFix153_1 392 q := by decide +kernel
private theorem elevenTwoOrbitOK153_1Suffix0 : ∀ q∈elevenTwoWires153_1Suffix0, orbitChoiceFast elevenTwoShape153 elevenTwoFix153_1 392 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape153 elevenTwoFix153_1 392 q) elevenTwoWires153_1_0 elevenTwoWires153_1_1 elevenTwoOrbitOK153_1_0 elevenTwoOrbitOK153_1_1

theorem elevenTwoOrbitOK153_1 : ∀ q∈elevenTwoWires153_1, orbitChoiceValid elevenTwoShape153 elevenTwoFix153_1 392 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape153 elevenTwoFix153_1 392 q (by decide +kernel) (elevenTwoOrbitOK153_1Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
