import CardinalityElevenTwoTree95Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK95_3_0 : ∀ q∈elevenTwoWires95_3_0, orbitChoiceFast elevenTwoShape95 elevenTwoFix95_3 452 q := by decide +kernel
private theorem elevenTwoOrbitOK95_3_1 : ∀ q∈elevenTwoWires95_3_1, orbitChoiceFast elevenTwoShape95 elevenTwoFix95_3 452 q := by decide +kernel
private theorem elevenTwoOrbitOK95_3_2 : ∀ q∈elevenTwoWires95_3_2, orbitChoiceFast elevenTwoShape95 elevenTwoFix95_3 452 q := by decide +kernel
private theorem elevenTwoOrbitOK95_3Suffix1 : ∀ q∈elevenTwoWires95_3Suffix1, orbitChoiceFast elevenTwoShape95 elevenTwoFix95_3 452 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape95 elevenTwoFix95_3 452 q) elevenTwoWires95_3_1 elevenTwoWires95_3_2 elevenTwoOrbitOK95_3_1 elevenTwoOrbitOK95_3_2
private theorem elevenTwoOrbitOK95_3Suffix0 : ∀ q∈elevenTwoWires95_3Suffix0, orbitChoiceFast elevenTwoShape95 elevenTwoFix95_3 452 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape95 elevenTwoFix95_3 452 q) elevenTwoWires95_3_0 elevenTwoWires95_3Suffix1 elevenTwoOrbitOK95_3_0 elevenTwoOrbitOK95_3Suffix1

theorem elevenTwoOrbitOK95_3 : ∀ q∈elevenTwoWires95_3, orbitChoiceValid elevenTwoShape95 elevenTwoFix95_3 452 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape95 elevenTwoFix95_3 452 q (by decide +kernel) (elevenTwoOrbitOK95_3Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
