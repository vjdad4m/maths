import CardinalityElevenTwoTree95Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK95_4_0 : ∀ q∈elevenTwoWires95_4_0, orbitChoiceFast elevenTwoShape95 elevenTwoFix95_4 197 q := by decide +kernel
private theorem elevenTwoOrbitOK95_4_1 : ∀ q∈elevenTwoWires95_4_1, orbitChoiceFast elevenTwoShape95 elevenTwoFix95_4 197 q := by decide +kernel
private theorem elevenTwoOrbitOK95_4_2 : ∀ q∈elevenTwoWires95_4_2, orbitChoiceFast elevenTwoShape95 elevenTwoFix95_4 197 q := by decide +kernel
private theorem elevenTwoOrbitOK95_4Suffix1 : ∀ q∈elevenTwoWires95_4Suffix1, orbitChoiceFast elevenTwoShape95 elevenTwoFix95_4 197 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape95 elevenTwoFix95_4 197 q) elevenTwoWires95_4_1 elevenTwoWires95_4_2 elevenTwoOrbitOK95_4_1 elevenTwoOrbitOK95_4_2
private theorem elevenTwoOrbitOK95_4Suffix0 : ∀ q∈elevenTwoWires95_4Suffix0, orbitChoiceFast elevenTwoShape95 elevenTwoFix95_4 197 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape95 elevenTwoFix95_4 197 q) elevenTwoWires95_4_0 elevenTwoWires95_4Suffix1 elevenTwoOrbitOK95_4_0 elevenTwoOrbitOK95_4Suffix1

theorem elevenTwoOrbitOK95_4 : ∀ q∈elevenTwoWires95_4, orbitChoiceValid elevenTwoShape95 elevenTwoFix95_4 197 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape95 elevenTwoFix95_4 197 q (by decide +kernel) (elevenTwoOrbitOK95_4Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
