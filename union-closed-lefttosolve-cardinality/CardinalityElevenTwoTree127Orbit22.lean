import CardinalityElevenTwoTree127Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK127_22_0 : ∀ q∈elevenTwoWires127_22_0, orbitChoiceFast elevenTwoShape127 elevenTwoFix127_22 77 q := by decide +kernel
private theorem elevenTwoOrbitOK127_22_1 : ∀ q∈elevenTwoWires127_22_1, orbitChoiceFast elevenTwoShape127 elevenTwoFix127_22 77 q := by decide +kernel
private theorem elevenTwoOrbitOK127_22_2 : ∀ q∈elevenTwoWires127_22_2, orbitChoiceFast elevenTwoShape127 elevenTwoFix127_22 77 q := by decide +kernel
private theorem elevenTwoOrbitOK127_22Suffix1 : ∀ q∈elevenTwoWires127_22Suffix1, orbitChoiceFast elevenTwoShape127 elevenTwoFix127_22 77 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape127 elevenTwoFix127_22 77 q) elevenTwoWires127_22_1 elevenTwoWires127_22_2 elevenTwoOrbitOK127_22_1 elevenTwoOrbitOK127_22_2
private theorem elevenTwoOrbitOK127_22Suffix0 : ∀ q∈elevenTwoWires127_22Suffix0, orbitChoiceFast elevenTwoShape127 elevenTwoFix127_22 77 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape127 elevenTwoFix127_22 77 q) elevenTwoWires127_22_0 elevenTwoWires127_22Suffix1 elevenTwoOrbitOK127_22_0 elevenTwoOrbitOK127_22Suffix1

theorem elevenTwoOrbitOK127_22 : ∀ q∈elevenTwoWires127_22, orbitChoiceValid elevenTwoShape127 elevenTwoFix127_22 77 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape127 elevenTwoFix127_22 77 q (by decide +kernel) (elevenTwoOrbitOK127_22Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
