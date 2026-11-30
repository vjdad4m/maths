import CardinalityElevenTwoTree127Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK127_23_0 : ∀ q∈elevenTwoWires127_23_0, orbitChoiceFast elevenTwoShape127 elevenTwoFix127_23 205 q := by decide +kernel
private theorem elevenTwoOrbitOK127_23_1 : ∀ q∈elevenTwoWires127_23_1, orbitChoiceFast elevenTwoShape127 elevenTwoFix127_23 205 q := by decide +kernel
private theorem elevenTwoOrbitOK127_23_2 : ∀ q∈elevenTwoWires127_23_2, orbitChoiceFast elevenTwoShape127 elevenTwoFix127_23 205 q := by decide +kernel
private theorem elevenTwoOrbitOK127_23Suffix1 : ∀ q∈elevenTwoWires127_23Suffix1, orbitChoiceFast elevenTwoShape127 elevenTwoFix127_23 205 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape127 elevenTwoFix127_23 205 q) elevenTwoWires127_23_1 elevenTwoWires127_23_2 elevenTwoOrbitOK127_23_1 elevenTwoOrbitOK127_23_2
private theorem elevenTwoOrbitOK127_23Suffix0 : ∀ q∈elevenTwoWires127_23Suffix0, orbitChoiceFast elevenTwoShape127 elevenTwoFix127_23 205 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape127 elevenTwoFix127_23 205 q) elevenTwoWires127_23_0 elevenTwoWires127_23Suffix1 elevenTwoOrbitOK127_23_0 elevenTwoOrbitOK127_23Suffix1

theorem elevenTwoOrbitOK127_23 : ∀ q∈elevenTwoWires127_23, orbitChoiceValid elevenTwoShape127 elevenTwoFix127_23 205 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape127 elevenTwoFix127_23 205 q (by decide +kernel) (elevenTwoOrbitOK127_23Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
