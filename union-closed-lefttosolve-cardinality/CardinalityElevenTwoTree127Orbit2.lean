import CardinalityElevenTwoTree127Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK127_2_0 : ∀ q∈elevenTwoWires127_2_0, orbitChoiceFast elevenTwoShape127 elevenTwoFix127_2 60 q := by decide +kernel
private theorem elevenTwoOrbitOK127_2_1 : ∀ q∈elevenTwoWires127_2_1, orbitChoiceFast elevenTwoShape127 elevenTwoFix127_2 60 q := by decide +kernel
private theorem elevenTwoOrbitOK127_2_2 : ∀ q∈elevenTwoWires127_2_2, orbitChoiceFast elevenTwoShape127 elevenTwoFix127_2 60 q := by decide +kernel
private theorem elevenTwoOrbitOK127_2_3 : ∀ q∈elevenTwoWires127_2_3, orbitChoiceFast elevenTwoShape127 elevenTwoFix127_2 60 q := by decide +kernel
private theorem elevenTwoOrbitOK127_2_4 : ∀ q∈elevenTwoWires127_2_4, orbitChoiceFast elevenTwoShape127 elevenTwoFix127_2 60 q := by decide +kernel
private theorem elevenTwoOrbitOK127_2Suffix3 : ∀ q∈elevenTwoWires127_2Suffix3, orbitChoiceFast elevenTwoShape127 elevenTwoFix127_2 60 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape127 elevenTwoFix127_2 60 q) elevenTwoWires127_2_3 elevenTwoWires127_2_4 elevenTwoOrbitOK127_2_3 elevenTwoOrbitOK127_2_4
private theorem elevenTwoOrbitOK127_2Suffix2 : ∀ q∈elevenTwoWires127_2Suffix2, orbitChoiceFast elevenTwoShape127 elevenTwoFix127_2 60 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape127 elevenTwoFix127_2 60 q) elevenTwoWires127_2_2 elevenTwoWires127_2Suffix3 elevenTwoOrbitOK127_2_2 elevenTwoOrbitOK127_2Suffix3
private theorem elevenTwoOrbitOK127_2Suffix1 : ∀ q∈elevenTwoWires127_2Suffix1, orbitChoiceFast elevenTwoShape127 elevenTwoFix127_2 60 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape127 elevenTwoFix127_2 60 q) elevenTwoWires127_2_1 elevenTwoWires127_2Suffix2 elevenTwoOrbitOK127_2_1 elevenTwoOrbitOK127_2Suffix2
private theorem elevenTwoOrbitOK127_2Suffix0 : ∀ q∈elevenTwoWires127_2Suffix0, orbitChoiceFast elevenTwoShape127 elevenTwoFix127_2 60 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape127 elevenTwoFix127_2 60 q) elevenTwoWires127_2_0 elevenTwoWires127_2Suffix1 elevenTwoOrbitOK127_2_0 elevenTwoOrbitOK127_2Suffix1

theorem elevenTwoOrbitOK127_2 : ∀ q∈elevenTwoWires127_2, orbitChoiceValid elevenTwoShape127 elevenTwoFix127_2 60 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape127 elevenTwoFix127_2 60 q (by decide +kernel) (elevenTwoOrbitOK127_2Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
