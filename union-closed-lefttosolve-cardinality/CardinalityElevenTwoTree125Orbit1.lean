import CardinalityElevenTwoTree125Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK125_1_0 : ∀ q∈elevenTwoWires125_1_0, orbitChoiceFast elevenTwoShape125 elevenTwoFix125_1 28 q := by decide +kernel
private theorem elevenTwoOrbitOK125_1_1 : ∀ q∈elevenTwoWires125_1_1, orbitChoiceFast elevenTwoShape125 elevenTwoFix125_1 28 q := by decide +kernel
private theorem elevenTwoOrbitOK125_1_2 : ∀ q∈elevenTwoWires125_1_2, orbitChoiceFast elevenTwoShape125 elevenTwoFix125_1 28 q := by decide +kernel
private theorem elevenTwoOrbitOK125_1Suffix1 : ∀ q∈elevenTwoWires125_1Suffix1, orbitChoiceFast elevenTwoShape125 elevenTwoFix125_1 28 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape125 elevenTwoFix125_1 28 q) elevenTwoWires125_1_1 elevenTwoWires125_1_2 elevenTwoOrbitOK125_1_1 elevenTwoOrbitOK125_1_2
private theorem elevenTwoOrbitOK125_1Suffix0 : ∀ q∈elevenTwoWires125_1Suffix0, orbitChoiceFast elevenTwoShape125 elevenTwoFix125_1 28 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape125 elevenTwoFix125_1 28 q) elevenTwoWires125_1_0 elevenTwoWires125_1Suffix1 elevenTwoOrbitOK125_1_0 elevenTwoOrbitOK125_1Suffix1

theorem elevenTwoOrbitOK125_1 : ∀ q∈elevenTwoWires125_1, orbitChoiceValid elevenTwoShape125 elevenTwoFix125_1 28 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape125 elevenTwoFix125_1 28 q (by decide +kernel) (elevenTwoOrbitOK125_1Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
