import CardinalityElevenTwoTree127Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK127_3_0 : ∀ q∈elevenTwoWires127_3_0, orbitChoiceFast elevenTwoShape127 elevenTwoFix127_3 29 q := by decide +kernel
private theorem elevenTwoOrbitOK127_3_1 : ∀ q∈elevenTwoWires127_3_1, orbitChoiceFast elevenTwoShape127 elevenTwoFix127_3 29 q := by decide +kernel
private theorem elevenTwoOrbitOK127_3_2 : ∀ q∈elevenTwoWires127_3_2, orbitChoiceFast elevenTwoShape127 elevenTwoFix127_3 29 q := by decide +kernel
private theorem elevenTwoOrbitOK127_3_3 : ∀ q∈elevenTwoWires127_3_3, orbitChoiceFast elevenTwoShape127 elevenTwoFix127_3 29 q := by decide +kernel
private theorem elevenTwoOrbitOK127_3_4 : ∀ q∈elevenTwoWires127_3_4, orbitChoiceFast elevenTwoShape127 elevenTwoFix127_3 29 q := by decide +kernel
private theorem elevenTwoOrbitOK127_3Suffix3 : ∀ q∈elevenTwoWires127_3Suffix3, orbitChoiceFast elevenTwoShape127 elevenTwoFix127_3 29 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape127 elevenTwoFix127_3 29 q) elevenTwoWires127_3_3 elevenTwoWires127_3_4 elevenTwoOrbitOK127_3_3 elevenTwoOrbitOK127_3_4
private theorem elevenTwoOrbitOK127_3Suffix2 : ∀ q∈elevenTwoWires127_3Suffix2, orbitChoiceFast elevenTwoShape127 elevenTwoFix127_3 29 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape127 elevenTwoFix127_3 29 q) elevenTwoWires127_3_2 elevenTwoWires127_3Suffix3 elevenTwoOrbitOK127_3_2 elevenTwoOrbitOK127_3Suffix3
private theorem elevenTwoOrbitOK127_3Suffix1 : ∀ q∈elevenTwoWires127_3Suffix1, orbitChoiceFast elevenTwoShape127 elevenTwoFix127_3 29 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape127 elevenTwoFix127_3 29 q) elevenTwoWires127_3_1 elevenTwoWires127_3Suffix2 elevenTwoOrbitOK127_3_1 elevenTwoOrbitOK127_3Suffix2
private theorem elevenTwoOrbitOK127_3Suffix0 : ∀ q∈elevenTwoWires127_3Suffix0, orbitChoiceFast elevenTwoShape127 elevenTwoFix127_3 29 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape127 elevenTwoFix127_3 29 q) elevenTwoWires127_3_0 elevenTwoWires127_3Suffix1 elevenTwoOrbitOK127_3_0 elevenTwoOrbitOK127_3Suffix1

theorem elevenTwoOrbitOK127_3 : ∀ q∈elevenTwoWires127_3, orbitChoiceValid elevenTwoShape127 elevenTwoFix127_3 29 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape127 elevenTwoFix127_3 29 q (by decide +kernel) (elevenTwoOrbitOK127_3Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
