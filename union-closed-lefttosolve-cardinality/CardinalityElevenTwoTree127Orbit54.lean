import CardinalityElevenTwoTree127Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK127_54_0 : ∀ q∈elevenTwoWires127_54_0, orbitChoiceFast elevenTwoShape127 elevenTwoFix127_54 1572 q := by decide +kernel
private theorem elevenTwoOrbitOK127_54_1 : ∀ q∈elevenTwoWires127_54_1, orbitChoiceFast elevenTwoShape127 elevenTwoFix127_54 1572 q := by decide +kernel
private theorem elevenTwoOrbitOK127_54Suffix0 : ∀ q∈elevenTwoWires127_54Suffix0, orbitChoiceFast elevenTwoShape127 elevenTwoFix127_54 1572 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape127 elevenTwoFix127_54 1572 q) elevenTwoWires127_54_0 elevenTwoWires127_54_1 elevenTwoOrbitOK127_54_0 elevenTwoOrbitOK127_54_1

theorem elevenTwoOrbitOK127_54 : ∀ q∈elevenTwoWires127_54, orbitChoiceValid elevenTwoShape127 elevenTwoFix127_54 1572 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape127 elevenTwoFix127_54 1572 q (by decide +kernel) (elevenTwoOrbitOK127_54Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
