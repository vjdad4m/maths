import CardinalityElevenTwoTree172Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK172_15_0 : ∀ q∈elevenTwoWires172_15_0, orbitChoiceFast elevenTwoShape172 elevenTwoFix172_15 592 q := by decide +kernel
private theorem elevenTwoOrbitOK172_15_1 : ∀ q∈elevenTwoWires172_15_1, orbitChoiceFast elevenTwoShape172 elevenTwoFix172_15 592 q := by decide +kernel
private theorem elevenTwoOrbitOK172_15Suffix0 : ∀ q∈elevenTwoWires172_15Suffix0, orbitChoiceFast elevenTwoShape172 elevenTwoFix172_15 592 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape172 elevenTwoFix172_15 592 q) elevenTwoWires172_15_0 elevenTwoWires172_15_1 elevenTwoOrbitOK172_15_0 elevenTwoOrbitOK172_15_1

theorem elevenTwoOrbitOK172_15 : ∀ q∈elevenTwoWires172_15, orbitChoiceValid elevenTwoShape172 elevenTwoFix172_15 592 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape172 elevenTwoFix172_15 592 q (by decide +kernel) (elevenTwoOrbitOK172_15Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
