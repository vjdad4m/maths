import CardinalityElevenTwoTree172Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK172_3_0 : ∀ q∈elevenTwoWires172_3_0, orbitChoiceFast elevenTwoShape172 elevenTwoFix172_3 248 q := by decide +kernel
private theorem elevenTwoOrbitOK172_3_1 : ∀ q∈elevenTwoWires172_3_1, orbitChoiceFast elevenTwoShape172 elevenTwoFix172_3 248 q := by decide +kernel
private theorem elevenTwoOrbitOK172_3_2 : ∀ q∈elevenTwoWires172_3_2, orbitChoiceFast elevenTwoShape172 elevenTwoFix172_3 248 q := by decide +kernel
private theorem elevenTwoOrbitOK172_3_3 : ∀ q∈elevenTwoWires172_3_3, orbitChoiceFast elevenTwoShape172 elevenTwoFix172_3 248 q := by decide +kernel
private theorem elevenTwoOrbitOK172_3_4 : ∀ q∈elevenTwoWires172_3_4, orbitChoiceFast elevenTwoShape172 elevenTwoFix172_3 248 q := by decide +kernel
private theorem elevenTwoOrbitOK172_3_5 : ∀ q∈elevenTwoWires172_3_5, orbitChoiceFast elevenTwoShape172 elevenTwoFix172_3 248 q := by decide +kernel
private theorem elevenTwoOrbitOK172_3_6 : ∀ q∈elevenTwoWires172_3_6, orbitChoiceFast elevenTwoShape172 elevenTwoFix172_3 248 q := by decide +kernel
private theorem elevenTwoOrbitOK172_3Suffix5 : ∀ q∈elevenTwoWires172_3Suffix5, orbitChoiceFast elevenTwoShape172 elevenTwoFix172_3 248 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape172 elevenTwoFix172_3 248 q) elevenTwoWires172_3_5 elevenTwoWires172_3_6 elevenTwoOrbitOK172_3_5 elevenTwoOrbitOK172_3_6
private theorem elevenTwoOrbitOK172_3Suffix4 : ∀ q∈elevenTwoWires172_3Suffix4, orbitChoiceFast elevenTwoShape172 elevenTwoFix172_3 248 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape172 elevenTwoFix172_3 248 q) elevenTwoWires172_3_4 elevenTwoWires172_3Suffix5 elevenTwoOrbitOK172_3_4 elevenTwoOrbitOK172_3Suffix5
private theorem elevenTwoOrbitOK172_3Suffix3 : ∀ q∈elevenTwoWires172_3Suffix3, orbitChoiceFast elevenTwoShape172 elevenTwoFix172_3 248 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape172 elevenTwoFix172_3 248 q) elevenTwoWires172_3_3 elevenTwoWires172_3Suffix4 elevenTwoOrbitOK172_3_3 elevenTwoOrbitOK172_3Suffix4
private theorem elevenTwoOrbitOK172_3Suffix2 : ∀ q∈elevenTwoWires172_3Suffix2, orbitChoiceFast elevenTwoShape172 elevenTwoFix172_3 248 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape172 elevenTwoFix172_3 248 q) elevenTwoWires172_3_2 elevenTwoWires172_3Suffix3 elevenTwoOrbitOK172_3_2 elevenTwoOrbitOK172_3Suffix3
private theorem elevenTwoOrbitOK172_3Suffix1 : ∀ q∈elevenTwoWires172_3Suffix1, orbitChoiceFast elevenTwoShape172 elevenTwoFix172_3 248 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape172 elevenTwoFix172_3 248 q) elevenTwoWires172_3_1 elevenTwoWires172_3Suffix2 elevenTwoOrbitOK172_3_1 elevenTwoOrbitOK172_3Suffix2
private theorem elevenTwoOrbitOK172_3Suffix0 : ∀ q∈elevenTwoWires172_3Suffix0, orbitChoiceFast elevenTwoShape172 elevenTwoFix172_3 248 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape172 elevenTwoFix172_3 248 q) elevenTwoWires172_3_0 elevenTwoWires172_3Suffix1 elevenTwoOrbitOK172_3_0 elevenTwoOrbitOK172_3Suffix1

theorem elevenTwoOrbitOK172_3 : ∀ q∈elevenTwoWires172_3, orbitChoiceValid elevenTwoShape172 elevenTwoFix172_3 248 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape172 elevenTwoFix172_3 248 q (by decide +kernel) (elevenTwoOrbitOK172_3Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
