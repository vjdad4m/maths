import CardinalityElevenTwoTree123Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK123_1_0 : ∀ q∈elevenTwoWires123_1_0, orbitChoiceFast elevenTwoShape123 elevenTwoFix123_1 1036 q := by decide +kernel
private theorem elevenTwoOrbitOK123_1_1 : ∀ q∈elevenTwoWires123_1_1, orbitChoiceFast elevenTwoShape123 elevenTwoFix123_1 1036 q := by decide +kernel
private theorem elevenTwoOrbitOK123_1Suffix0 : ∀ q∈elevenTwoWires123_1Suffix0, orbitChoiceFast elevenTwoShape123 elevenTwoFix123_1 1036 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape123 elevenTwoFix123_1 1036 q) elevenTwoWires123_1_0 elevenTwoWires123_1_1 elevenTwoOrbitOK123_1_0 elevenTwoOrbitOK123_1_1

theorem elevenTwoOrbitOK123_1 : ∀ q∈elevenTwoWires123_1, orbitChoiceValid elevenTwoShape123 elevenTwoFix123_1 1036 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape123 elevenTwoFix123_1 1036 q (by decide +kernel) (elevenTwoOrbitOK123_1Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
