import CardinalityElevenTwoTree109Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK109_1_0 : ∀ q∈elevenTwoWires109_1_0, orbitChoiceFast elevenTwoShape109 elevenTwoFix109_1 388 q := by decide +kernel
private theorem elevenTwoOrbitOK109_1_1 : ∀ q∈elevenTwoWires109_1_1, orbitChoiceFast elevenTwoShape109 elevenTwoFix109_1 388 q := by decide +kernel
private theorem elevenTwoOrbitOK109_1_2 : ∀ q∈elevenTwoWires109_1_2, orbitChoiceFast elevenTwoShape109 elevenTwoFix109_1 388 q := by decide +kernel
private theorem elevenTwoOrbitOK109_1Suffix1 : ∀ q∈elevenTwoWires109_1Suffix1, orbitChoiceFast elevenTwoShape109 elevenTwoFix109_1 388 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape109 elevenTwoFix109_1 388 q) elevenTwoWires109_1_1 elevenTwoWires109_1_2 elevenTwoOrbitOK109_1_1 elevenTwoOrbitOK109_1_2
private theorem elevenTwoOrbitOK109_1Suffix0 : ∀ q∈elevenTwoWires109_1Suffix0, orbitChoiceFast elevenTwoShape109 elevenTwoFix109_1 388 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape109 elevenTwoFix109_1 388 q) elevenTwoWires109_1_0 elevenTwoWires109_1Suffix1 elevenTwoOrbitOK109_1_0 elevenTwoOrbitOK109_1Suffix1

theorem elevenTwoOrbitOK109_1 : ∀ q∈elevenTwoWires109_1, orbitChoiceValid elevenTwoShape109 elevenTwoFix109_1 388 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape109 elevenTwoFix109_1 388 q (by decide +kernel) (elevenTwoOrbitOK109_1Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
