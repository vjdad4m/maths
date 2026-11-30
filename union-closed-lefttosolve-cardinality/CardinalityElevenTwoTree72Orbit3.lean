import CardinalityElevenTwoTree72Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK72_3_0 : ∀ q∈elevenTwoWires72_3_0, orbitChoiceFast elevenTwoShape72 elevenTwoFix72_3 97 q := by decide +kernel
private theorem elevenTwoOrbitOK72_3_1 : ∀ q∈elevenTwoWires72_3_1, orbitChoiceFast elevenTwoShape72 elevenTwoFix72_3 97 q := by decide +kernel
private theorem elevenTwoOrbitOK72_3Suffix0 : ∀ q∈elevenTwoWires72_3Suffix0, orbitChoiceFast elevenTwoShape72 elevenTwoFix72_3 97 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape72 elevenTwoFix72_3 97 q) elevenTwoWires72_3_0 elevenTwoWires72_3_1 elevenTwoOrbitOK72_3_0 elevenTwoOrbitOK72_3_1

theorem elevenTwoOrbitOK72_3 : ∀ q∈elevenTwoWires72_3, orbitChoiceValid elevenTwoShape72 elevenTwoFix72_3 97 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape72 elevenTwoFix72_3 97 q (by decide +kernel) (elevenTwoOrbitOK72_3Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
