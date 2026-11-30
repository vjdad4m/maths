import CardinalityElevenTwoTree127Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK127_24_0 : ∀ q∈elevenTwoWires127_24_0, orbitChoiceFast elevenTwoShape127 elevenTwoFix127_24 69 q := by decide +kernel
private theorem elevenTwoOrbitOK127_24_1 : ∀ q∈elevenTwoWires127_24_1, orbitChoiceFast elevenTwoShape127 elevenTwoFix127_24 69 q := by decide +kernel
private theorem elevenTwoOrbitOK127_24Suffix0 : ∀ q∈elevenTwoWires127_24Suffix0, orbitChoiceFast elevenTwoShape127 elevenTwoFix127_24 69 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape127 elevenTwoFix127_24 69 q) elevenTwoWires127_24_0 elevenTwoWires127_24_1 elevenTwoOrbitOK127_24_0 elevenTwoOrbitOK127_24_1

theorem elevenTwoOrbitOK127_24 : ∀ q∈elevenTwoWires127_24, orbitChoiceValid elevenTwoShape127 elevenTwoFix127_24 69 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape127 elevenTwoFix127_24 69 q (by decide +kernel) (elevenTwoOrbitOK127_24Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
