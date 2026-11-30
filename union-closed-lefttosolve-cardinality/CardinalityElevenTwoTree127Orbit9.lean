import CardinalityElevenTwoTree127Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK127_9_0 : ∀ q∈elevenTwoWires127_9_0, orbitChoiceFast elevenTwoShape127 elevenTwoFix127_9 205 q := by decide +kernel
private theorem elevenTwoOrbitOK127_9_1 : ∀ q∈elevenTwoWires127_9_1, orbitChoiceFast elevenTwoShape127 elevenTwoFix127_9 205 q := by decide +kernel
private theorem elevenTwoOrbitOK127_9_2 : ∀ q∈elevenTwoWires127_9_2, orbitChoiceFast elevenTwoShape127 elevenTwoFix127_9 205 q := by decide +kernel
private theorem elevenTwoOrbitOK127_9Suffix1 : ∀ q∈elevenTwoWires127_9Suffix1, orbitChoiceFast elevenTwoShape127 elevenTwoFix127_9 205 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape127 elevenTwoFix127_9 205 q) elevenTwoWires127_9_1 elevenTwoWires127_9_2 elevenTwoOrbitOK127_9_1 elevenTwoOrbitOK127_9_2
private theorem elevenTwoOrbitOK127_9Suffix0 : ∀ q∈elevenTwoWires127_9Suffix0, orbitChoiceFast elevenTwoShape127 elevenTwoFix127_9 205 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape127 elevenTwoFix127_9 205 q) elevenTwoWires127_9_0 elevenTwoWires127_9Suffix1 elevenTwoOrbitOK127_9_0 elevenTwoOrbitOK127_9Suffix1

theorem elevenTwoOrbitOK127_9 : ∀ q∈elevenTwoWires127_9, orbitChoiceValid elevenTwoShape127 elevenTwoFix127_9 205 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape127 elevenTwoFix127_9 205 q (by decide +kernel) (elevenTwoOrbitOK127_9Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
