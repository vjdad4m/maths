import CardinalityElevenTwoTree125Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK125_3_0 : ∀ q∈elevenTwoWires125_3_0, orbitChoiceFast elevenTwoShape125 elevenTwoFix125_3 13 q := by decide +kernel
private theorem elevenTwoOrbitOK125_3_1 : ∀ q∈elevenTwoWires125_3_1, orbitChoiceFast elevenTwoShape125 elevenTwoFix125_3 13 q := by decide +kernel
private theorem elevenTwoOrbitOK125_3Suffix0 : ∀ q∈elevenTwoWires125_3Suffix0, orbitChoiceFast elevenTwoShape125 elevenTwoFix125_3 13 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape125 elevenTwoFix125_3 13 q) elevenTwoWires125_3_0 elevenTwoWires125_3_1 elevenTwoOrbitOK125_3_0 elevenTwoOrbitOK125_3_1

theorem elevenTwoOrbitOK125_3 : ∀ q∈elevenTwoWires125_3, orbitChoiceValid elevenTwoShape125 elevenTwoFix125_3 13 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape125 elevenTwoFix125_3 13 q (by decide +kernel) (elevenTwoOrbitOK125_3Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
