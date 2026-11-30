import CardinalityElevenTwoTree127Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK127_15_0 : ∀ q∈elevenTwoWires127_15_0, orbitChoiceFast elevenTwoShape127 elevenTwoFix127_15 101 q := by decide +kernel
private theorem elevenTwoOrbitOK127_15_1 : ∀ q∈elevenTwoWires127_15_1, orbitChoiceFast elevenTwoShape127 elevenTwoFix127_15 101 q := by decide +kernel
private theorem elevenTwoOrbitOK127_15_2 : ∀ q∈elevenTwoWires127_15_2, orbitChoiceFast elevenTwoShape127 elevenTwoFix127_15 101 q := by decide +kernel
private theorem elevenTwoOrbitOK127_15Suffix1 : ∀ q∈elevenTwoWires127_15Suffix1, orbitChoiceFast elevenTwoShape127 elevenTwoFix127_15 101 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape127 elevenTwoFix127_15 101 q) elevenTwoWires127_15_1 elevenTwoWires127_15_2 elevenTwoOrbitOK127_15_1 elevenTwoOrbitOK127_15_2
private theorem elevenTwoOrbitOK127_15Suffix0 : ∀ q∈elevenTwoWires127_15Suffix0, orbitChoiceFast elevenTwoShape127 elevenTwoFix127_15 101 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape127 elevenTwoFix127_15 101 q) elevenTwoWires127_15_0 elevenTwoWires127_15Suffix1 elevenTwoOrbitOK127_15_0 elevenTwoOrbitOK127_15Suffix1

theorem elevenTwoOrbitOK127_15 : ∀ q∈elevenTwoWires127_15, orbitChoiceValid elevenTwoShape127 elevenTwoFix127_15 101 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape127 elevenTwoFix127_15 101 q (by decide +kernel) (elevenTwoOrbitOK127_15Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
