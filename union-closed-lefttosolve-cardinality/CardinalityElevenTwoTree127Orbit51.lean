import CardinalityElevenTwoTree127Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK127_51_0 : ∀ q∈elevenTwoWires127_51_0, orbitChoiceFast elevenTwoShape127 elevenTwoFix127_51 101 q := by decide +kernel
private theorem elevenTwoOrbitOK127_51_1 : ∀ q∈elevenTwoWires127_51_1, orbitChoiceFast elevenTwoShape127 elevenTwoFix127_51 101 q := by decide +kernel
private theorem elevenTwoOrbitOK127_51_2 : ∀ q∈elevenTwoWires127_51_2, orbitChoiceFast elevenTwoShape127 elevenTwoFix127_51 101 q := by decide +kernel
private theorem elevenTwoOrbitOK127_51Suffix1 : ∀ q∈elevenTwoWires127_51Suffix1, orbitChoiceFast elevenTwoShape127 elevenTwoFix127_51 101 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape127 elevenTwoFix127_51 101 q) elevenTwoWires127_51_1 elevenTwoWires127_51_2 elevenTwoOrbitOK127_51_1 elevenTwoOrbitOK127_51_2
private theorem elevenTwoOrbitOK127_51Suffix0 : ∀ q∈elevenTwoWires127_51Suffix0, orbitChoiceFast elevenTwoShape127 elevenTwoFix127_51 101 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape127 elevenTwoFix127_51 101 q) elevenTwoWires127_51_0 elevenTwoWires127_51Suffix1 elevenTwoOrbitOK127_51_0 elevenTwoOrbitOK127_51Suffix1

theorem elevenTwoOrbitOK127_51 : ∀ q∈elevenTwoWires127_51, orbitChoiceValid elevenTwoShape127 elevenTwoFix127_51 101 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape127 elevenTwoFix127_51 101 q (by decide +kernel) (elevenTwoOrbitOK127_51Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
