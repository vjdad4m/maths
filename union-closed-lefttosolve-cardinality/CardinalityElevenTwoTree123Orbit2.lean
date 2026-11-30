import CardinalityElevenTwoTree123Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK123_2_0 : ∀ q∈elevenTwoWires123_2_0, orbitChoiceFast elevenTwoShape123 elevenTwoFix123_2 28 q := by decide +kernel
private theorem elevenTwoOrbitOK123_2_1 : ∀ q∈elevenTwoWires123_2_1, orbitChoiceFast elevenTwoShape123 elevenTwoFix123_2 28 q := by decide +kernel
private theorem elevenTwoOrbitOK123_2Suffix0 : ∀ q∈elevenTwoWires123_2Suffix0, orbitChoiceFast elevenTwoShape123 elevenTwoFix123_2 28 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape123 elevenTwoFix123_2 28 q) elevenTwoWires123_2_0 elevenTwoWires123_2_1 elevenTwoOrbitOK123_2_0 elevenTwoOrbitOK123_2_1

theorem elevenTwoOrbitOK123_2 : ∀ q∈elevenTwoWires123_2, orbitChoiceValid elevenTwoShape123 elevenTwoFix123_2 28 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape123 elevenTwoFix123_2 28 q (by decide +kernel) (elevenTwoOrbitOK123_2Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
