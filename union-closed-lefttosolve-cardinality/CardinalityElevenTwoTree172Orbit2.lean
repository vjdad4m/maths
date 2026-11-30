import CardinalityElevenTwoTree172Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK172_2_0 : ∀ q∈elevenTwoWires172_2_0, orbitChoiceFast elevenTwoShape172 elevenTwoFix172_2 120 q := by decide +kernel
private theorem elevenTwoOrbitOK172_2_1 : ∀ q∈elevenTwoWires172_2_1, orbitChoiceFast elevenTwoShape172 elevenTwoFix172_2 120 q := by decide +kernel
private theorem elevenTwoOrbitOK172_2_2 : ∀ q∈elevenTwoWires172_2_2, orbitChoiceFast elevenTwoShape172 elevenTwoFix172_2 120 q := by decide +kernel
private theorem elevenTwoOrbitOK172_2_3 : ∀ q∈elevenTwoWires172_2_3, orbitChoiceFast elevenTwoShape172 elevenTwoFix172_2 120 q := by decide +kernel
private theorem elevenTwoOrbitOK172_2_4 : ∀ q∈elevenTwoWires172_2_4, orbitChoiceFast elevenTwoShape172 elevenTwoFix172_2 120 q := by decide +kernel
private theorem elevenTwoOrbitOK172_2_5 : ∀ q∈elevenTwoWires172_2_5, orbitChoiceFast elevenTwoShape172 elevenTwoFix172_2 120 q := by decide +kernel
private theorem elevenTwoOrbitOK172_2_6 : ∀ q∈elevenTwoWires172_2_6, orbitChoiceFast elevenTwoShape172 elevenTwoFix172_2 120 q := by decide +kernel
private theorem elevenTwoOrbitOK172_2_7 : ∀ q∈elevenTwoWires172_2_7, orbitChoiceFast elevenTwoShape172 elevenTwoFix172_2 120 q := by decide +kernel
private theorem elevenTwoOrbitOK172_2_8 : ∀ q∈elevenTwoWires172_2_8, orbitChoiceFast elevenTwoShape172 elevenTwoFix172_2 120 q := by decide +kernel
private theorem elevenTwoOrbitOK172_2Suffix7 : ∀ q∈elevenTwoWires172_2Suffix7, orbitChoiceFast elevenTwoShape172 elevenTwoFix172_2 120 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape172 elevenTwoFix172_2 120 q) elevenTwoWires172_2_7 elevenTwoWires172_2_8 elevenTwoOrbitOK172_2_7 elevenTwoOrbitOK172_2_8
private theorem elevenTwoOrbitOK172_2Suffix6 : ∀ q∈elevenTwoWires172_2Suffix6, orbitChoiceFast elevenTwoShape172 elevenTwoFix172_2 120 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape172 elevenTwoFix172_2 120 q) elevenTwoWires172_2_6 elevenTwoWires172_2Suffix7 elevenTwoOrbitOK172_2_6 elevenTwoOrbitOK172_2Suffix7
private theorem elevenTwoOrbitOK172_2Suffix5 : ∀ q∈elevenTwoWires172_2Suffix5, orbitChoiceFast elevenTwoShape172 elevenTwoFix172_2 120 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape172 elevenTwoFix172_2 120 q) elevenTwoWires172_2_5 elevenTwoWires172_2Suffix6 elevenTwoOrbitOK172_2_5 elevenTwoOrbitOK172_2Suffix6
private theorem elevenTwoOrbitOK172_2Suffix4 : ∀ q∈elevenTwoWires172_2Suffix4, orbitChoiceFast elevenTwoShape172 elevenTwoFix172_2 120 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape172 elevenTwoFix172_2 120 q) elevenTwoWires172_2_4 elevenTwoWires172_2Suffix5 elevenTwoOrbitOK172_2_4 elevenTwoOrbitOK172_2Suffix5
private theorem elevenTwoOrbitOK172_2Suffix3 : ∀ q∈elevenTwoWires172_2Suffix3, orbitChoiceFast elevenTwoShape172 elevenTwoFix172_2 120 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape172 elevenTwoFix172_2 120 q) elevenTwoWires172_2_3 elevenTwoWires172_2Suffix4 elevenTwoOrbitOK172_2_3 elevenTwoOrbitOK172_2Suffix4
private theorem elevenTwoOrbitOK172_2Suffix2 : ∀ q∈elevenTwoWires172_2Suffix2, orbitChoiceFast elevenTwoShape172 elevenTwoFix172_2 120 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape172 elevenTwoFix172_2 120 q) elevenTwoWires172_2_2 elevenTwoWires172_2Suffix3 elevenTwoOrbitOK172_2_2 elevenTwoOrbitOK172_2Suffix3
private theorem elevenTwoOrbitOK172_2Suffix1 : ∀ q∈elevenTwoWires172_2Suffix1, orbitChoiceFast elevenTwoShape172 elevenTwoFix172_2 120 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape172 elevenTwoFix172_2 120 q) elevenTwoWires172_2_1 elevenTwoWires172_2Suffix2 elevenTwoOrbitOK172_2_1 elevenTwoOrbitOK172_2Suffix2
private theorem elevenTwoOrbitOK172_2Suffix0 : ∀ q∈elevenTwoWires172_2Suffix0, orbitChoiceFast elevenTwoShape172 elevenTwoFix172_2 120 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape172 elevenTwoFix172_2 120 q) elevenTwoWires172_2_0 elevenTwoWires172_2Suffix1 elevenTwoOrbitOK172_2_0 elevenTwoOrbitOK172_2Suffix1

theorem elevenTwoOrbitOK172_2 : ∀ q∈elevenTwoWires172_2, orbitChoiceValid elevenTwoShape172 elevenTwoFix172_2 120 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape172 elevenTwoFix172_2 120 q (by decide +kernel) (elevenTwoOrbitOK172_2Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
