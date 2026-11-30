import CardinalityElevenTwoTree109Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK109_2_0 : ∀ q∈elevenTwoWires109_2_0, orbitChoiceFast elevenTwoShape109 elevenTwoFix109_2 389 q := by decide +kernel
private theorem elevenTwoOrbitOK109_2_1 : ∀ q∈elevenTwoWires109_2_1, orbitChoiceFast elevenTwoShape109 elevenTwoFix109_2 389 q := by decide +kernel
private theorem elevenTwoOrbitOK109_2_2 : ∀ q∈elevenTwoWires109_2_2, orbitChoiceFast elevenTwoShape109 elevenTwoFix109_2 389 q := by decide +kernel
private theorem elevenTwoOrbitOK109_2Suffix1 : ∀ q∈elevenTwoWires109_2Suffix1, orbitChoiceFast elevenTwoShape109 elevenTwoFix109_2 389 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape109 elevenTwoFix109_2 389 q) elevenTwoWires109_2_1 elevenTwoWires109_2_2 elevenTwoOrbitOK109_2_1 elevenTwoOrbitOK109_2_2
private theorem elevenTwoOrbitOK109_2Suffix0 : ∀ q∈elevenTwoWires109_2Suffix0, orbitChoiceFast elevenTwoShape109 elevenTwoFix109_2 389 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape109 elevenTwoFix109_2 389 q) elevenTwoWires109_2_0 elevenTwoWires109_2Suffix1 elevenTwoOrbitOK109_2_0 elevenTwoOrbitOK109_2Suffix1

theorem elevenTwoOrbitOK109_2 : ∀ q∈elevenTwoWires109_2, orbitChoiceValid elevenTwoShape109 elevenTwoFix109_2 389 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape109 elevenTwoFix109_2 389 q (by decide +kernel) (elevenTwoOrbitOK109_2Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
