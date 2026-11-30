import CardinalityElevenTwoTree172Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK172_1_0 : ∀ q∈elevenTwoWires172_1_0, orbitChoiceFast elevenTwoShape172 elevenTwoFix172_1 56 q := by decide +kernel
private theorem elevenTwoOrbitOK172_1_1 : ∀ q∈elevenTwoWires172_1_1, orbitChoiceFast elevenTwoShape172 elevenTwoFix172_1 56 q := by decide +kernel
private theorem elevenTwoOrbitOK172_1_2 : ∀ q∈elevenTwoWires172_1_2, orbitChoiceFast elevenTwoShape172 elevenTwoFix172_1 56 q := by decide +kernel
private theorem elevenTwoOrbitOK172_1_3 : ∀ q∈elevenTwoWires172_1_3, orbitChoiceFast elevenTwoShape172 elevenTwoFix172_1 56 q := by decide +kernel
private theorem elevenTwoOrbitOK172_1_4 : ∀ q∈elevenTwoWires172_1_4, orbitChoiceFast elevenTwoShape172 elevenTwoFix172_1 56 q := by decide +kernel
private theorem elevenTwoOrbitOK172_1_5 : ∀ q∈elevenTwoWires172_1_5, orbitChoiceFast elevenTwoShape172 elevenTwoFix172_1 56 q := by decide +kernel
private theorem elevenTwoOrbitOK172_1_6 : ∀ q∈elevenTwoWires172_1_6, orbitChoiceFast elevenTwoShape172 elevenTwoFix172_1 56 q := by decide +kernel
private theorem elevenTwoOrbitOK172_1Suffix5 : ∀ q∈elevenTwoWires172_1Suffix5, orbitChoiceFast elevenTwoShape172 elevenTwoFix172_1 56 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape172 elevenTwoFix172_1 56 q) elevenTwoWires172_1_5 elevenTwoWires172_1_6 elevenTwoOrbitOK172_1_5 elevenTwoOrbitOK172_1_6
private theorem elevenTwoOrbitOK172_1Suffix4 : ∀ q∈elevenTwoWires172_1Suffix4, orbitChoiceFast elevenTwoShape172 elevenTwoFix172_1 56 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape172 elevenTwoFix172_1 56 q) elevenTwoWires172_1_4 elevenTwoWires172_1Suffix5 elevenTwoOrbitOK172_1_4 elevenTwoOrbitOK172_1Suffix5
private theorem elevenTwoOrbitOK172_1Suffix3 : ∀ q∈elevenTwoWires172_1Suffix3, orbitChoiceFast elevenTwoShape172 elevenTwoFix172_1 56 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape172 elevenTwoFix172_1 56 q) elevenTwoWires172_1_3 elevenTwoWires172_1Suffix4 elevenTwoOrbitOK172_1_3 elevenTwoOrbitOK172_1Suffix4
private theorem elevenTwoOrbitOK172_1Suffix2 : ∀ q∈elevenTwoWires172_1Suffix2, orbitChoiceFast elevenTwoShape172 elevenTwoFix172_1 56 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape172 elevenTwoFix172_1 56 q) elevenTwoWires172_1_2 elevenTwoWires172_1Suffix3 elevenTwoOrbitOK172_1_2 elevenTwoOrbitOK172_1Suffix3
private theorem elevenTwoOrbitOK172_1Suffix1 : ∀ q∈elevenTwoWires172_1Suffix1, orbitChoiceFast elevenTwoShape172 elevenTwoFix172_1 56 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape172 elevenTwoFix172_1 56 q) elevenTwoWires172_1_1 elevenTwoWires172_1Suffix2 elevenTwoOrbitOK172_1_1 elevenTwoOrbitOK172_1Suffix2
private theorem elevenTwoOrbitOK172_1Suffix0 : ∀ q∈elevenTwoWires172_1Suffix0, orbitChoiceFast elevenTwoShape172 elevenTwoFix172_1 56 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape172 elevenTwoFix172_1 56 q) elevenTwoWires172_1_0 elevenTwoWires172_1Suffix1 elevenTwoOrbitOK172_1_0 elevenTwoOrbitOK172_1Suffix1

theorem elevenTwoOrbitOK172_1 : ∀ q∈elevenTwoWires172_1, orbitChoiceValid elevenTwoShape172 elevenTwoFix172_1 56 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape172 elevenTwoFix172_1 56 q (by decide +kernel) (elevenTwoOrbitOK172_1Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
