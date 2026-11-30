import CardinalityElevenTwoTree95Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK95_1_0 : ∀ q∈elevenTwoWires95_1_0, orbitChoiceFast elevenTwoShape95 elevenTwoFix95_1 196 q := by decide +kernel
private theorem elevenTwoOrbitOK95_1_1 : ∀ q∈elevenTwoWires95_1_1, orbitChoiceFast elevenTwoShape95 elevenTwoFix95_1 196 q := by decide +kernel
private theorem elevenTwoOrbitOK95_1_2 : ∀ q∈elevenTwoWires95_1_2, orbitChoiceFast elevenTwoShape95 elevenTwoFix95_1 196 q := by decide +kernel
private theorem elevenTwoOrbitOK95_1Suffix1 : ∀ q∈elevenTwoWires95_1Suffix1, orbitChoiceFast elevenTwoShape95 elevenTwoFix95_1 196 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape95 elevenTwoFix95_1 196 q) elevenTwoWires95_1_1 elevenTwoWires95_1_2 elevenTwoOrbitOK95_1_1 elevenTwoOrbitOK95_1_2
private theorem elevenTwoOrbitOK95_1Suffix0 : ∀ q∈elevenTwoWires95_1Suffix0, orbitChoiceFast elevenTwoShape95 elevenTwoFix95_1 196 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape95 elevenTwoFix95_1 196 q) elevenTwoWires95_1_0 elevenTwoWires95_1Suffix1 elevenTwoOrbitOK95_1_0 elevenTwoOrbitOK95_1Suffix1

theorem elevenTwoOrbitOK95_1 : ∀ q∈elevenTwoWires95_1, orbitChoiceValid elevenTwoShape95 elevenTwoFix95_1 196 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape95 elevenTwoFix95_1 196 q (by decide +kernel) (elevenTwoOrbitOK95_1Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
