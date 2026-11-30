import CardinalityElevenTwoTree72Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK72_2_0 : ∀ q∈elevenTwoWires72_2_0, orbitChoiceFast elevenTwoShape72 elevenTwoFix72_2 225 q := by decide +kernel
private theorem elevenTwoOrbitOK72_2_1 : ∀ q∈elevenTwoWires72_2_1, orbitChoiceFast elevenTwoShape72 elevenTwoFix72_2 225 q := by decide +kernel
private theorem elevenTwoOrbitOK72_2_2 : ∀ q∈elevenTwoWires72_2_2, orbitChoiceFast elevenTwoShape72 elevenTwoFix72_2 225 q := by decide +kernel
private theorem elevenTwoOrbitOK72_2Suffix1 : ∀ q∈elevenTwoWires72_2Suffix1, orbitChoiceFast elevenTwoShape72 elevenTwoFix72_2 225 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape72 elevenTwoFix72_2 225 q) elevenTwoWires72_2_1 elevenTwoWires72_2_2 elevenTwoOrbitOK72_2_1 elevenTwoOrbitOK72_2_2
private theorem elevenTwoOrbitOK72_2Suffix0 : ∀ q∈elevenTwoWires72_2Suffix0, orbitChoiceFast elevenTwoShape72 elevenTwoFix72_2 225 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape72 elevenTwoFix72_2 225 q) elevenTwoWires72_2_0 elevenTwoWires72_2Suffix1 elevenTwoOrbitOK72_2_0 elevenTwoOrbitOK72_2Suffix1

theorem elevenTwoOrbitOK72_2 : ∀ q∈elevenTwoWires72_2, orbitChoiceValid elevenTwoShape72 elevenTwoFix72_2 225 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape72 elevenTwoFix72_2 225 q (by decide +kernel) (elevenTwoOrbitOK72_2Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
