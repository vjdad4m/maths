import CardinalityElevenTwoTree127Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK127_53_0 : ∀ q∈elevenTwoWires127_53_0, orbitChoiceFast elevenTwoShape127 elevenTwoFix127_53 100 q := by decide +kernel
private theorem elevenTwoOrbitOK127_53_1 : ∀ q∈elevenTwoWires127_53_1, orbitChoiceFast elevenTwoShape127 elevenTwoFix127_53 100 q := by decide +kernel
private theorem elevenTwoOrbitOK127_53_2 : ∀ q∈elevenTwoWires127_53_2, orbitChoiceFast elevenTwoShape127 elevenTwoFix127_53 100 q := by decide +kernel
private theorem elevenTwoOrbitOK127_53Suffix1 : ∀ q∈elevenTwoWires127_53Suffix1, orbitChoiceFast elevenTwoShape127 elevenTwoFix127_53 100 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape127 elevenTwoFix127_53 100 q) elevenTwoWires127_53_1 elevenTwoWires127_53_2 elevenTwoOrbitOK127_53_1 elevenTwoOrbitOK127_53_2
private theorem elevenTwoOrbitOK127_53Suffix0 : ∀ q∈elevenTwoWires127_53Suffix0, orbitChoiceFast elevenTwoShape127 elevenTwoFix127_53 100 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape127 elevenTwoFix127_53 100 q) elevenTwoWires127_53_0 elevenTwoWires127_53Suffix1 elevenTwoOrbitOK127_53_0 elevenTwoOrbitOK127_53Suffix1

theorem elevenTwoOrbitOK127_53 : ∀ q∈elevenTwoWires127_53, orbitChoiceValid elevenTwoShape127 elevenTwoFix127_53 100 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape127 elevenTwoFix127_53 100 q (by decide +kernel) (elevenTwoOrbitOK127_53Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
