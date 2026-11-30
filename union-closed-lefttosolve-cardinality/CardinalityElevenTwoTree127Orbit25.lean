import CardinalityElevenTwoTree127Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK127_25_0 : ∀ q∈elevenTwoWires127_25_0, orbitChoiceFast elevenTwoShape127 elevenTwoFix127_25 197 q := by decide +kernel
private theorem elevenTwoOrbitOK127_25_1 : ∀ q∈elevenTwoWires127_25_1, orbitChoiceFast elevenTwoShape127 elevenTwoFix127_25 197 q := by decide +kernel
private theorem elevenTwoOrbitOK127_25Suffix0 : ∀ q∈elevenTwoWires127_25Suffix0, orbitChoiceFast elevenTwoShape127 elevenTwoFix127_25 197 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape127 elevenTwoFix127_25 197 q) elevenTwoWires127_25_0 elevenTwoWires127_25_1 elevenTwoOrbitOK127_25_0 elevenTwoOrbitOK127_25_1

theorem elevenTwoOrbitOK127_25 : ∀ q∈elevenTwoWires127_25, orbitChoiceValid elevenTwoShape127 elevenTwoFix127_25 197 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape127 elevenTwoFix127_25 197 q (by decide +kernel) (elevenTwoOrbitOK127_25Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
