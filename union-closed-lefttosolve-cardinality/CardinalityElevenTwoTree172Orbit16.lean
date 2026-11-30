import CardinalityElevenTwoTree172Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK172_16_0 : ∀ q∈elevenTwoWires172_16_0, orbitChoiceFast elevenTwoShape172 elevenTwoFix172_16 720 q := by decide +kernel
private theorem elevenTwoOrbitOK172_16_1 : ∀ q∈elevenTwoWires172_16_1, orbitChoiceFast elevenTwoShape172 elevenTwoFix172_16 720 q := by decide +kernel
private theorem elevenTwoOrbitOK172_16Suffix0 : ∀ q∈elevenTwoWires172_16Suffix0, orbitChoiceFast elevenTwoShape172 elevenTwoFix172_16 720 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape172 elevenTwoFix172_16 720 q) elevenTwoWires172_16_0 elevenTwoWires172_16_1 elevenTwoOrbitOK172_16_0 elevenTwoOrbitOK172_16_1

theorem elevenTwoOrbitOK172_16 : ∀ q∈elevenTwoWires172_16, orbitChoiceValid elevenTwoShape172 elevenTwoFix172_16 720 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape172 elevenTwoFix172_16 720 q (by decide +kernel) (elevenTwoOrbitOK172_16Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
