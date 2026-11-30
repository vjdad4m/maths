import CardinalityElevenTwoTree127Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK127_4_0 : ∀ q∈elevenTwoWires127_4_0, orbitChoiceFast elevenTwoShape127 elevenTwoFix127_4 61 q := by decide +kernel
private theorem elevenTwoOrbitOK127_4_1 : ∀ q∈elevenTwoWires127_4_1, orbitChoiceFast elevenTwoShape127 elevenTwoFix127_4 61 q := by decide +kernel
private theorem elevenTwoOrbitOK127_4_2 : ∀ q∈elevenTwoWires127_4_2, orbitChoiceFast elevenTwoShape127 elevenTwoFix127_4 61 q := by decide +kernel
private theorem elevenTwoOrbitOK127_4_3 : ∀ q∈elevenTwoWires127_4_3, orbitChoiceFast elevenTwoShape127 elevenTwoFix127_4 61 q := by decide +kernel
private theorem elevenTwoOrbitOK127_4_4 : ∀ q∈elevenTwoWires127_4_4, orbitChoiceFast elevenTwoShape127 elevenTwoFix127_4 61 q := by decide +kernel
private theorem elevenTwoOrbitOK127_4Suffix3 : ∀ q∈elevenTwoWires127_4Suffix3, orbitChoiceFast elevenTwoShape127 elevenTwoFix127_4 61 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape127 elevenTwoFix127_4 61 q) elevenTwoWires127_4_3 elevenTwoWires127_4_4 elevenTwoOrbitOK127_4_3 elevenTwoOrbitOK127_4_4
private theorem elevenTwoOrbitOK127_4Suffix2 : ∀ q∈elevenTwoWires127_4Suffix2, orbitChoiceFast elevenTwoShape127 elevenTwoFix127_4 61 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape127 elevenTwoFix127_4 61 q) elevenTwoWires127_4_2 elevenTwoWires127_4Suffix3 elevenTwoOrbitOK127_4_2 elevenTwoOrbitOK127_4Suffix3
private theorem elevenTwoOrbitOK127_4Suffix1 : ∀ q∈elevenTwoWires127_4Suffix1, orbitChoiceFast elevenTwoShape127 elevenTwoFix127_4 61 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape127 elevenTwoFix127_4 61 q) elevenTwoWires127_4_1 elevenTwoWires127_4Suffix2 elevenTwoOrbitOK127_4_1 elevenTwoOrbitOK127_4Suffix2
private theorem elevenTwoOrbitOK127_4Suffix0 : ∀ q∈elevenTwoWires127_4Suffix0, orbitChoiceFast elevenTwoShape127 elevenTwoFix127_4 61 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape127 elevenTwoFix127_4 61 q) elevenTwoWires127_4_0 elevenTwoWires127_4Suffix1 elevenTwoOrbitOK127_4_0 elevenTwoOrbitOK127_4Suffix1

theorem elevenTwoOrbitOK127_4 : ∀ q∈elevenTwoWires127_4, orbitChoiceValid elevenTwoShape127 elevenTwoFix127_4 61 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape127 elevenTwoFix127_4 61 q (by decide +kernel) (elevenTwoOrbitOK127_4Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
