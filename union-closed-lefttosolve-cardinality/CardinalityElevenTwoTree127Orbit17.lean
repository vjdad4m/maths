import CardinalityElevenTwoTree127Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK127_17_0 : ∀ q∈elevenTwoWires127_17_0, orbitChoiceFast elevenTwoShape127 elevenTwoFix127_17 37 q := by decide +kernel
private theorem elevenTwoOrbitOK127_17_1 : ∀ q∈elevenTwoWires127_17_1, orbitChoiceFast elevenTwoShape127 elevenTwoFix127_17 37 q := by decide +kernel
private theorem elevenTwoOrbitOK127_17Suffix0 : ∀ q∈elevenTwoWires127_17Suffix0, orbitChoiceFast elevenTwoShape127 elevenTwoFix127_17 37 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape127 elevenTwoFix127_17 37 q) elevenTwoWires127_17_0 elevenTwoWires127_17_1 elevenTwoOrbitOK127_17_0 elevenTwoOrbitOK127_17_1

theorem elevenTwoOrbitOK127_17 : ∀ q∈elevenTwoWires127_17, orbitChoiceValid elevenTwoShape127 elevenTwoFix127_17 37 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape127 elevenTwoFix127_17 37 q (by decide +kernel) (elevenTwoOrbitOK127_17Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
