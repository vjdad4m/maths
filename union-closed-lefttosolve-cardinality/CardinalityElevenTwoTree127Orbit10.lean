import CardinalityElevenTwoTree127Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK127_10_0 : ∀ q∈elevenTwoWires127_10_0, orbitChoiceFast elevenTwoShape127 elevenTwoFix127_10 69 q := by decide +kernel
private theorem elevenTwoOrbitOK127_10_1 : ∀ q∈elevenTwoWires127_10_1, orbitChoiceFast elevenTwoShape127 elevenTwoFix127_10 69 q := by decide +kernel
private theorem elevenTwoOrbitOK127_10Suffix0 : ∀ q∈elevenTwoWires127_10Suffix0, orbitChoiceFast elevenTwoShape127 elevenTwoFix127_10 69 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape127 elevenTwoFix127_10 69 q) elevenTwoWires127_10_0 elevenTwoWires127_10_1 elevenTwoOrbitOK127_10_0 elevenTwoOrbitOK127_10_1

theorem elevenTwoOrbitOK127_10 : ∀ q∈elevenTwoWires127_10, orbitChoiceValid elevenTwoShape127 elevenTwoFix127_10 69 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape127 elevenTwoFix127_10 69 q (by decide +kernel) (elevenTwoOrbitOK127_10Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
