import CardinalityElevenTwoTree172Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK172_6_0 : ∀ q∈elevenTwoWires172_6_0, orbitChoiceFast elevenTwoShape172 elevenTwoFix172_6 408 q := by decide +kernel
private theorem elevenTwoOrbitOK172_6_1 : ∀ q∈elevenTwoWires172_6_1, orbitChoiceFast elevenTwoShape172 elevenTwoFix172_6 408 q := by decide +kernel
private theorem elevenTwoOrbitOK172_6_2 : ∀ q∈elevenTwoWires172_6_2, orbitChoiceFast elevenTwoShape172 elevenTwoFix172_6 408 q := by decide +kernel
private theorem elevenTwoOrbitOK172_6_3 : ∀ q∈elevenTwoWires172_6_3, orbitChoiceFast elevenTwoShape172 elevenTwoFix172_6 408 q := by decide +kernel
private theorem elevenTwoOrbitOK172_6_4 : ∀ q∈elevenTwoWires172_6_4, orbitChoiceFast elevenTwoShape172 elevenTwoFix172_6 408 q := by decide +kernel
private theorem elevenTwoOrbitOK172_6Suffix3 : ∀ q∈elevenTwoWires172_6Suffix3, orbitChoiceFast elevenTwoShape172 elevenTwoFix172_6 408 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape172 elevenTwoFix172_6 408 q) elevenTwoWires172_6_3 elevenTwoWires172_6_4 elevenTwoOrbitOK172_6_3 elevenTwoOrbitOK172_6_4
private theorem elevenTwoOrbitOK172_6Suffix2 : ∀ q∈elevenTwoWires172_6Suffix2, orbitChoiceFast elevenTwoShape172 elevenTwoFix172_6 408 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape172 elevenTwoFix172_6 408 q) elevenTwoWires172_6_2 elevenTwoWires172_6Suffix3 elevenTwoOrbitOK172_6_2 elevenTwoOrbitOK172_6Suffix3
private theorem elevenTwoOrbitOK172_6Suffix1 : ∀ q∈elevenTwoWires172_6Suffix1, orbitChoiceFast elevenTwoShape172 elevenTwoFix172_6 408 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape172 elevenTwoFix172_6 408 q) elevenTwoWires172_6_1 elevenTwoWires172_6Suffix2 elevenTwoOrbitOK172_6_1 elevenTwoOrbitOK172_6Suffix2
private theorem elevenTwoOrbitOK172_6Suffix0 : ∀ q∈elevenTwoWires172_6Suffix0, orbitChoiceFast elevenTwoShape172 elevenTwoFix172_6 408 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape172 elevenTwoFix172_6 408 q) elevenTwoWires172_6_0 elevenTwoWires172_6Suffix1 elevenTwoOrbitOK172_6_0 elevenTwoOrbitOK172_6Suffix1

theorem elevenTwoOrbitOK172_6 : ∀ q∈elevenTwoWires172_6, orbitChoiceValid elevenTwoShape172 elevenTwoFix172_6 408 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape172 elevenTwoFix172_6 408 q (by decide +kernel) (elevenTwoOrbitOK172_6Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
