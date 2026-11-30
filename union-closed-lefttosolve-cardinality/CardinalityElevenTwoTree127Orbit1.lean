import CardinalityElevenTwoTree127Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK127_1_0 : ∀ q∈elevenTwoWires127_1_0, orbitChoiceFast elevenTwoShape127 elevenTwoFix127_1 28 q := by decide +kernel
private theorem elevenTwoOrbitOK127_1_1 : ∀ q∈elevenTwoWires127_1_1, orbitChoiceFast elevenTwoShape127 elevenTwoFix127_1 28 q := by decide +kernel
private theorem elevenTwoOrbitOK127_1_2 : ∀ q∈elevenTwoWires127_1_2, orbitChoiceFast elevenTwoShape127 elevenTwoFix127_1 28 q := by decide +kernel
private theorem elevenTwoOrbitOK127_1_3 : ∀ q∈elevenTwoWires127_1_3, orbitChoiceFast elevenTwoShape127 elevenTwoFix127_1 28 q := by decide +kernel
private theorem elevenTwoOrbitOK127_1_4 : ∀ q∈elevenTwoWires127_1_4, orbitChoiceFast elevenTwoShape127 elevenTwoFix127_1 28 q := by decide +kernel
private theorem elevenTwoOrbitOK127_1Suffix3 : ∀ q∈elevenTwoWires127_1Suffix3, orbitChoiceFast elevenTwoShape127 elevenTwoFix127_1 28 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape127 elevenTwoFix127_1 28 q) elevenTwoWires127_1_3 elevenTwoWires127_1_4 elevenTwoOrbitOK127_1_3 elevenTwoOrbitOK127_1_4
private theorem elevenTwoOrbitOK127_1Suffix2 : ∀ q∈elevenTwoWires127_1Suffix2, orbitChoiceFast elevenTwoShape127 elevenTwoFix127_1 28 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape127 elevenTwoFix127_1 28 q) elevenTwoWires127_1_2 elevenTwoWires127_1Suffix3 elevenTwoOrbitOK127_1_2 elevenTwoOrbitOK127_1Suffix3
private theorem elevenTwoOrbitOK127_1Suffix1 : ∀ q∈elevenTwoWires127_1Suffix1, orbitChoiceFast elevenTwoShape127 elevenTwoFix127_1 28 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape127 elevenTwoFix127_1 28 q) elevenTwoWires127_1_1 elevenTwoWires127_1Suffix2 elevenTwoOrbitOK127_1_1 elevenTwoOrbitOK127_1Suffix2
private theorem elevenTwoOrbitOK127_1Suffix0 : ∀ q∈elevenTwoWires127_1Suffix0, orbitChoiceFast elevenTwoShape127 elevenTwoFix127_1 28 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape127 elevenTwoFix127_1 28 q) elevenTwoWires127_1_0 elevenTwoWires127_1Suffix1 elevenTwoOrbitOK127_1_0 elevenTwoOrbitOK127_1Suffix1

theorem elevenTwoOrbitOK127_1 : ∀ q∈elevenTwoWires127_1, orbitChoiceValid elevenTwoShape127 elevenTwoFix127_1 28 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape127 elevenTwoFix127_1 28 q (by decide +kernel) (elevenTwoOrbitOK127_1Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
