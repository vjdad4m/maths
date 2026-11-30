import CardinalityElevenTwoTree95Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK95_2_0 : ∀ q∈elevenTwoWires95_2_0, orbitChoiceFast elevenTwoShape95 elevenTwoFix95_2 448 q := by decide +kernel
private theorem elevenTwoOrbitOK95_2_1 : ∀ q∈elevenTwoWires95_2_1, orbitChoiceFast elevenTwoShape95 elevenTwoFix95_2 448 q := by decide +kernel
private theorem elevenTwoOrbitOK95_2Suffix0 : ∀ q∈elevenTwoWires95_2Suffix0, orbitChoiceFast elevenTwoShape95 elevenTwoFix95_2 448 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape95 elevenTwoFix95_2 448 q) elevenTwoWires95_2_0 elevenTwoWires95_2_1 elevenTwoOrbitOK95_2_0 elevenTwoOrbitOK95_2_1

theorem elevenTwoOrbitOK95_2 : ∀ q∈elevenTwoWires95_2, orbitChoiceValid elevenTwoShape95 elevenTwoFix95_2 448 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape95 elevenTwoFix95_2 448 q (by decide +kernel) (elevenTwoOrbitOK95_2Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
