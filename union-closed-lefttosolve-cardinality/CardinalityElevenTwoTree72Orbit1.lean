import CardinalityElevenTwoTree72Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK72_1_0 : ∀ q∈elevenTwoWires72_1_0, orbitChoiceFast elevenTwoShape72 elevenTwoFix72_1 224 q := by decide +kernel
private theorem elevenTwoOrbitOK72_1_1 : ∀ q∈elevenTwoWires72_1_1, orbitChoiceFast elevenTwoShape72 elevenTwoFix72_1 224 q := by decide +kernel
private theorem elevenTwoOrbitOK72_1_2 : ∀ q∈elevenTwoWires72_1_2, orbitChoiceFast elevenTwoShape72 elevenTwoFix72_1 224 q := by decide +kernel
private theorem elevenTwoOrbitOK72_1Suffix1 : ∀ q∈elevenTwoWires72_1Suffix1, orbitChoiceFast elevenTwoShape72 elevenTwoFix72_1 224 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape72 elevenTwoFix72_1 224 q) elevenTwoWires72_1_1 elevenTwoWires72_1_2 elevenTwoOrbitOK72_1_1 elevenTwoOrbitOK72_1_2
private theorem elevenTwoOrbitOK72_1Suffix0 : ∀ q∈elevenTwoWires72_1Suffix0, orbitChoiceFast elevenTwoShape72 elevenTwoFix72_1 224 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape72 elevenTwoFix72_1 224 q) elevenTwoWires72_1_0 elevenTwoWires72_1Suffix1 elevenTwoOrbitOK72_1_0 elevenTwoOrbitOK72_1Suffix1

theorem elevenTwoOrbitOK72_1 : ∀ q∈elevenTwoWires72_1, orbitChoiceValid elevenTwoShape72 elevenTwoFix72_1 224 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape72 elevenTwoFix72_1 224 q (by decide +kernel) (elevenTwoOrbitOK72_1Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
