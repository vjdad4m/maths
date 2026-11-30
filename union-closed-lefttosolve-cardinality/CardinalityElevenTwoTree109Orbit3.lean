import CardinalityElevenTwoTree109Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK109_3_0 : ∀ q∈elevenTwoWires109_3_0, orbitChoiceFast elevenTwoShape109 elevenTwoFix109_3 140 q := by decide +kernel
private theorem elevenTwoOrbitOK109_3_1 : ∀ q∈elevenTwoWires109_3_1, orbitChoiceFast elevenTwoShape109 elevenTwoFix109_3 140 q := by decide +kernel
private theorem elevenTwoOrbitOK109_3Suffix0 : ∀ q∈elevenTwoWires109_3Suffix0, orbitChoiceFast elevenTwoShape109 elevenTwoFix109_3 140 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape109 elevenTwoFix109_3 140 q) elevenTwoWires109_3_0 elevenTwoWires109_3_1 elevenTwoOrbitOK109_3_0 elevenTwoOrbitOK109_3_1

theorem elevenTwoOrbitOK109_3 : ∀ q∈elevenTwoWires109_3, orbitChoiceValid elevenTwoShape109 elevenTwoFix109_3 140 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape109 elevenTwoFix109_3 140 q (by decide +kernel) (elevenTwoOrbitOK109_3Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
