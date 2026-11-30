import CardinalityElevenTwoTree191Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK191_2_0 : ∀ q∈elevenTwoWires191_2_0, orbitChoiceFast elevenTwoShape191 elevenTwoFix191_2 198 q := by decide +kernel
private theorem elevenTwoOrbitOK191_2_1 : ∀ q∈elevenTwoWires191_2_1, orbitChoiceFast elevenTwoShape191 elevenTwoFix191_2 198 q := by decide +kernel
private theorem elevenTwoOrbitOK191_2_2 : ∀ q∈elevenTwoWires191_2_2, orbitChoiceFast elevenTwoShape191 elevenTwoFix191_2 198 q := by decide +kernel
private theorem elevenTwoOrbitOK191_2_3 : ∀ q∈elevenTwoWires191_2_3, orbitChoiceFast elevenTwoShape191 elevenTwoFix191_2 198 q := by decide +kernel
private theorem elevenTwoOrbitOK191_2_4 : ∀ q∈elevenTwoWires191_2_4, orbitChoiceFast elevenTwoShape191 elevenTwoFix191_2 198 q := by decide +kernel
private theorem elevenTwoOrbitOK191_2_5 : ∀ q∈elevenTwoWires191_2_5, orbitChoiceFast elevenTwoShape191 elevenTwoFix191_2 198 q := by decide +kernel
private theorem elevenTwoOrbitOK191_2_6 : ∀ q∈elevenTwoWires191_2_6, orbitChoiceFast elevenTwoShape191 elevenTwoFix191_2 198 q := by decide +kernel
private theorem elevenTwoOrbitOK191_2_7 : ∀ q∈elevenTwoWires191_2_7, orbitChoiceFast elevenTwoShape191 elevenTwoFix191_2 198 q := by decide +kernel
private theorem elevenTwoOrbitOK191_2Suffix6 : ∀ q∈elevenTwoWires191_2Suffix6, orbitChoiceFast elevenTwoShape191 elevenTwoFix191_2 198 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape191 elevenTwoFix191_2 198 q) elevenTwoWires191_2_6 elevenTwoWires191_2_7 elevenTwoOrbitOK191_2_6 elevenTwoOrbitOK191_2_7
private theorem elevenTwoOrbitOK191_2Suffix5 : ∀ q∈elevenTwoWires191_2Suffix5, orbitChoiceFast elevenTwoShape191 elevenTwoFix191_2 198 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape191 elevenTwoFix191_2 198 q) elevenTwoWires191_2_5 elevenTwoWires191_2Suffix6 elevenTwoOrbitOK191_2_5 elevenTwoOrbitOK191_2Suffix6
private theorem elevenTwoOrbitOK191_2Suffix4 : ∀ q∈elevenTwoWires191_2Suffix4, orbitChoiceFast elevenTwoShape191 elevenTwoFix191_2 198 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape191 elevenTwoFix191_2 198 q) elevenTwoWires191_2_4 elevenTwoWires191_2Suffix5 elevenTwoOrbitOK191_2_4 elevenTwoOrbitOK191_2Suffix5
private theorem elevenTwoOrbitOK191_2Suffix3 : ∀ q∈elevenTwoWires191_2Suffix3, orbitChoiceFast elevenTwoShape191 elevenTwoFix191_2 198 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape191 elevenTwoFix191_2 198 q) elevenTwoWires191_2_3 elevenTwoWires191_2Suffix4 elevenTwoOrbitOK191_2_3 elevenTwoOrbitOK191_2Suffix4
private theorem elevenTwoOrbitOK191_2Suffix2 : ∀ q∈elevenTwoWires191_2Suffix2, orbitChoiceFast elevenTwoShape191 elevenTwoFix191_2 198 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape191 elevenTwoFix191_2 198 q) elevenTwoWires191_2_2 elevenTwoWires191_2Suffix3 elevenTwoOrbitOK191_2_2 elevenTwoOrbitOK191_2Suffix3
private theorem elevenTwoOrbitOK191_2Suffix1 : ∀ q∈elevenTwoWires191_2Suffix1, orbitChoiceFast elevenTwoShape191 elevenTwoFix191_2 198 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape191 elevenTwoFix191_2 198 q) elevenTwoWires191_2_1 elevenTwoWires191_2Suffix2 elevenTwoOrbitOK191_2_1 elevenTwoOrbitOK191_2Suffix2
private theorem elevenTwoOrbitOK191_2Suffix0 : ∀ q∈elevenTwoWires191_2Suffix0, orbitChoiceFast elevenTwoShape191 elevenTwoFix191_2 198 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape191 elevenTwoFix191_2 198 q) elevenTwoWires191_2_0 elevenTwoWires191_2Suffix1 elevenTwoOrbitOK191_2_0 elevenTwoOrbitOK191_2Suffix1

theorem elevenTwoOrbitOK191_2 : ∀ q∈elevenTwoWires191_2, orbitChoiceValid elevenTwoShape191 elevenTwoFix191_2 198 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape191 elevenTwoFix191_2 198 q (by decide +kernel) (elevenTwoOrbitOK191_2Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
