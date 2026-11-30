import CardinalityElevenTwoTree125Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK125_2_0 : ∀ q∈elevenTwoWires125_2_0, orbitChoiceFast elevenTwoShape125 elevenTwoFix125_2 29 q := by decide +kernel
private theorem elevenTwoOrbitOK125_2_1 : ∀ q∈elevenTwoWires125_2_1, orbitChoiceFast elevenTwoShape125 elevenTwoFix125_2 29 q := by decide +kernel
private theorem elevenTwoOrbitOK125_2_2 : ∀ q∈elevenTwoWires125_2_2, orbitChoiceFast elevenTwoShape125 elevenTwoFix125_2 29 q := by decide +kernel
private theorem elevenTwoOrbitOK125_2Suffix1 : ∀ q∈elevenTwoWires125_2Suffix1, orbitChoiceFast elevenTwoShape125 elevenTwoFix125_2 29 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape125 elevenTwoFix125_2 29 q) elevenTwoWires125_2_1 elevenTwoWires125_2_2 elevenTwoOrbitOK125_2_1 elevenTwoOrbitOK125_2_2
private theorem elevenTwoOrbitOK125_2Suffix0 : ∀ q∈elevenTwoWires125_2Suffix0, orbitChoiceFast elevenTwoShape125 elevenTwoFix125_2 29 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape125 elevenTwoFix125_2 29 q) elevenTwoWires125_2_0 elevenTwoWires125_2Suffix1 elevenTwoOrbitOK125_2_0 elevenTwoOrbitOK125_2Suffix1

theorem elevenTwoOrbitOK125_2 : ∀ q∈elevenTwoWires125_2, orbitChoiceValid elevenTwoShape125 elevenTwoFix125_2 29 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape125 elevenTwoFix125_2 29 q (by decide +kernel) (elevenTwoOrbitOK125_2Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
