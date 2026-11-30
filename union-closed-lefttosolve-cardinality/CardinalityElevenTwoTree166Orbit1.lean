import CardinalityElevenTwoTree166Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK166_1_0 : ∀ q∈elevenTwoWires166_1_0, orbitChoiceFast elevenTwoShape166 elevenTwoFix166_1 536 q := by decide +kernel
private theorem elevenTwoOrbitOK166_1_1 : ∀ q∈elevenTwoWires166_1_1, orbitChoiceFast elevenTwoShape166 elevenTwoFix166_1 536 q := by decide +kernel
private theorem elevenTwoOrbitOK166_1Suffix0 : ∀ q∈elevenTwoWires166_1Suffix0, orbitChoiceFast elevenTwoShape166 elevenTwoFix166_1 536 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape166 elevenTwoFix166_1 536 q) elevenTwoWires166_1_0 elevenTwoWires166_1_1 elevenTwoOrbitOK166_1_0 elevenTwoOrbitOK166_1_1

theorem elevenTwoOrbitOK166_1 : ∀ q∈elevenTwoWires166_1, orbitChoiceValid elevenTwoShape166 elevenTwoFix166_1 536 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape166 elevenTwoFix166_1 536 q (by decide +kernel) (elevenTwoOrbitOK166_1Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
