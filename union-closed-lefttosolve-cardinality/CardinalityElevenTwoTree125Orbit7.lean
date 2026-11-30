import CardinalityElevenTwoTree125Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK125_7_0 : ∀ q∈elevenTwoWires125_7_0, orbitChoiceFast elevenTwoShape125 elevenTwoFix125_7 100 q := by decide +kernel
private theorem elevenTwoOrbitOK125_7_1 : ∀ q∈elevenTwoWires125_7_1, orbitChoiceFast elevenTwoShape125 elevenTwoFix125_7 100 q := by decide +kernel
private theorem elevenTwoOrbitOK125_7Suffix0 : ∀ q∈elevenTwoWires125_7Suffix0, orbitChoiceFast elevenTwoShape125 elevenTwoFix125_7 100 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape125 elevenTwoFix125_7 100 q) elevenTwoWires125_7_0 elevenTwoWires125_7_1 elevenTwoOrbitOK125_7_0 elevenTwoOrbitOK125_7_1

theorem elevenTwoOrbitOK125_7 : ∀ q∈elevenTwoWires125_7, orbitChoiceValid elevenTwoShape125 elevenTwoFix125_7 100 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape125 elevenTwoFix125_7 100 q (by decide +kernel) (elevenTwoOrbitOK125_7Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
