import CardinalityElevenTwoTree161Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK161_1_0 : ∀ q∈elevenTwoWires161_1_0, orbitChoiceFast elevenTwoShape161 elevenTwoFix161_1 776 q := by decide +kernel
private theorem elevenTwoOrbitOK161_1_1 : ∀ q∈elevenTwoWires161_1_1, orbitChoiceFast elevenTwoShape161 elevenTwoFix161_1 776 q := by decide +kernel
private theorem elevenTwoOrbitOK161_1Suffix0 : ∀ q∈elevenTwoWires161_1Suffix0, orbitChoiceFast elevenTwoShape161 elevenTwoFix161_1 776 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape161 elevenTwoFix161_1 776 q) elevenTwoWires161_1_0 elevenTwoWires161_1_1 elevenTwoOrbitOK161_1_0 elevenTwoOrbitOK161_1_1

theorem elevenTwoOrbitOK161_1 : ∀ q∈elevenTwoWires161_1, orbitChoiceValid elevenTwoShape161 elevenTwoFix161_1 776 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape161 elevenTwoFix161_1 776 q (by decide +kernel) (elevenTwoOrbitOK161_1Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
