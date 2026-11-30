import CardinalityElevenTwoTree20Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK20_1_0 : ∀ q∈elevenTwoWires20_1_0, orbitChoiceFast elevenTwoShape20 elevenTwoFix20_1 385 q := by decide +kernel
private theorem elevenTwoOrbitOK20_1_1 : ∀ q∈elevenTwoWires20_1_1, orbitChoiceFast elevenTwoShape20 elevenTwoFix20_1 385 q := by decide +kernel
private theorem elevenTwoOrbitOK20_1Suffix0 : ∀ q∈elevenTwoWires20_1Suffix0, orbitChoiceFast elevenTwoShape20 elevenTwoFix20_1 385 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape20 elevenTwoFix20_1 385 q) elevenTwoWires20_1_0 elevenTwoWires20_1_1 elevenTwoOrbitOK20_1_0 elevenTwoOrbitOK20_1_1

theorem elevenTwoOrbitOK20_1 : ∀ q∈elevenTwoWires20_1, orbitChoiceValid elevenTwoShape20 elevenTwoFix20_1 385 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape20 elevenTwoFix20_1 385 q (by decide +kernel) (elevenTwoOrbitOK20_1Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
