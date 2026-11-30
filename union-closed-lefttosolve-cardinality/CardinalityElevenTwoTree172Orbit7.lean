import CardinalityElevenTwoTree172Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK172_7_0 : ∀ q∈elevenTwoWires172_7_0, orbitChoiceFast elevenTwoShape172 elevenTwoFix172_7 920 q := by decide +kernel
private theorem elevenTwoOrbitOK172_7_1 : ∀ q∈elevenTwoWires172_7_1, orbitChoiceFast elevenTwoShape172 elevenTwoFix172_7 920 q := by decide +kernel
private theorem elevenTwoOrbitOK172_7_2 : ∀ q∈elevenTwoWires172_7_2, orbitChoiceFast elevenTwoShape172 elevenTwoFix172_7 920 q := by decide +kernel
private theorem elevenTwoOrbitOK172_7Suffix1 : ∀ q∈elevenTwoWires172_7Suffix1, orbitChoiceFast elevenTwoShape172 elevenTwoFix172_7 920 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape172 elevenTwoFix172_7 920 q) elevenTwoWires172_7_1 elevenTwoWires172_7_2 elevenTwoOrbitOK172_7_1 elevenTwoOrbitOK172_7_2
private theorem elevenTwoOrbitOK172_7Suffix0 : ∀ q∈elevenTwoWires172_7Suffix0, orbitChoiceFast elevenTwoShape172 elevenTwoFix172_7 920 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape172 elevenTwoFix172_7 920 q) elevenTwoWires172_7_0 elevenTwoWires172_7Suffix1 elevenTwoOrbitOK172_7_0 elevenTwoOrbitOK172_7Suffix1

theorem elevenTwoOrbitOK172_7 : ∀ q∈elevenTwoWires172_7, orbitChoiceValid elevenTwoShape172 elevenTwoFix172_7 920 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape172 elevenTwoFix172_7 920 q (by decide +kernel) (elevenTwoOrbitOK172_7Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
