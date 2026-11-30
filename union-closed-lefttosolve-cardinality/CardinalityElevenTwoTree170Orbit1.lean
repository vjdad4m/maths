import CardinalityElevenTwoTree170Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK170_1_0 : ∀ q∈elevenTwoWires170_1_0, orbitChoiceFast elevenTwoShape170 elevenTwoFix170_1 56 q := by decide +kernel
private theorem elevenTwoOrbitOK170_1_1 : ∀ q∈elevenTwoWires170_1_1, orbitChoiceFast elevenTwoShape170 elevenTwoFix170_1 56 q := by decide +kernel
private theorem elevenTwoOrbitOK170_1Suffix0 : ∀ q∈elevenTwoWires170_1Suffix0, orbitChoiceFast elevenTwoShape170 elevenTwoFix170_1 56 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape170 elevenTwoFix170_1 56 q) elevenTwoWires170_1_0 elevenTwoWires170_1_1 elevenTwoOrbitOK170_1_0 elevenTwoOrbitOK170_1_1

theorem elevenTwoOrbitOK170_1 : ∀ q∈elevenTwoWires170_1, orbitChoiceValid elevenTwoShape170 elevenTwoFix170_1 56 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape170 elevenTwoFix170_1 56 q (by decide +kernel) (elevenTwoOrbitOK170_1Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
