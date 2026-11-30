import CardinalityElevenTwoTree109Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK109_4_0 : ∀ q∈elevenTwoWires109_4_0, orbitChoiceFast elevenTwoShape109 elevenTwoFix109_4 396 q := by decide +kernel
private theorem elevenTwoOrbitOK109_4_1 : ∀ q∈elevenTwoWires109_4_1, orbitChoiceFast elevenTwoShape109 elevenTwoFix109_4 396 q := by decide +kernel
private theorem elevenTwoOrbitOK109_4_2 : ∀ q∈elevenTwoWires109_4_2, orbitChoiceFast elevenTwoShape109 elevenTwoFix109_4 396 q := by decide +kernel
private theorem elevenTwoOrbitOK109_4Suffix1 : ∀ q∈elevenTwoWires109_4Suffix1, orbitChoiceFast elevenTwoShape109 elevenTwoFix109_4 396 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape109 elevenTwoFix109_4 396 q) elevenTwoWires109_4_1 elevenTwoWires109_4_2 elevenTwoOrbitOK109_4_1 elevenTwoOrbitOK109_4_2
private theorem elevenTwoOrbitOK109_4Suffix0 : ∀ q∈elevenTwoWires109_4Suffix0, orbitChoiceFast elevenTwoShape109 elevenTwoFix109_4 396 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape109 elevenTwoFix109_4 396 q) elevenTwoWires109_4_0 elevenTwoWires109_4Suffix1 elevenTwoOrbitOK109_4_0 elevenTwoOrbitOK109_4Suffix1

theorem elevenTwoOrbitOK109_4 : ∀ q∈elevenTwoWires109_4, orbitChoiceValid elevenTwoShape109 elevenTwoFix109_4 396 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape109 elevenTwoFix109_4 396 q (by decide +kernel) (elevenTwoOrbitOK109_4Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
