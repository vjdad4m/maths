import CardinalityElevenTwoTree191Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK191_1_0 : ∀ q∈elevenTwoWires191_1_0, orbitChoiceFast elevenTwoShape191 elevenTwoFix191_1 194 q := by decide +kernel
private theorem elevenTwoOrbitOK191_1_1 : ∀ q∈elevenTwoWires191_1_1, orbitChoiceFast elevenTwoShape191 elevenTwoFix191_1 194 q := by decide +kernel
private theorem elevenTwoOrbitOK191_1_2 : ∀ q∈elevenTwoWires191_1_2, orbitChoiceFast elevenTwoShape191 elevenTwoFix191_1 194 q := by decide +kernel
private theorem elevenTwoOrbitOK191_1_3 : ∀ q∈elevenTwoWires191_1_3, orbitChoiceFast elevenTwoShape191 elevenTwoFix191_1 194 q := by decide +kernel
private theorem elevenTwoOrbitOK191_1_4 : ∀ q∈elevenTwoWires191_1_4, orbitChoiceFast elevenTwoShape191 elevenTwoFix191_1 194 q := by decide +kernel
private theorem elevenTwoOrbitOK191_1Suffix3 : ∀ q∈elevenTwoWires191_1Suffix3, orbitChoiceFast elevenTwoShape191 elevenTwoFix191_1 194 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape191 elevenTwoFix191_1 194 q) elevenTwoWires191_1_3 elevenTwoWires191_1_4 elevenTwoOrbitOK191_1_3 elevenTwoOrbitOK191_1_4
private theorem elevenTwoOrbitOK191_1Suffix2 : ∀ q∈elevenTwoWires191_1Suffix2, orbitChoiceFast elevenTwoShape191 elevenTwoFix191_1 194 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape191 elevenTwoFix191_1 194 q) elevenTwoWires191_1_2 elevenTwoWires191_1Suffix3 elevenTwoOrbitOK191_1_2 elevenTwoOrbitOK191_1Suffix3
private theorem elevenTwoOrbitOK191_1Suffix1 : ∀ q∈elevenTwoWires191_1Suffix1, orbitChoiceFast elevenTwoShape191 elevenTwoFix191_1 194 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape191 elevenTwoFix191_1 194 q) elevenTwoWires191_1_1 elevenTwoWires191_1Suffix2 elevenTwoOrbitOK191_1_1 elevenTwoOrbitOK191_1Suffix2
private theorem elevenTwoOrbitOK191_1Suffix0 : ∀ q∈elevenTwoWires191_1Suffix0, orbitChoiceFast elevenTwoShape191 elevenTwoFix191_1 194 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape191 elevenTwoFix191_1 194 q) elevenTwoWires191_1_0 elevenTwoWires191_1Suffix1 elevenTwoOrbitOK191_1_0 elevenTwoOrbitOK191_1Suffix1

theorem elevenTwoOrbitOK191_1 : ∀ q∈elevenTwoWires191_1, orbitChoiceValid elevenTwoShape191 elevenTwoFix191_1 194 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape191 elevenTwoFix191_1 194 q (by decide +kernel) (elevenTwoOrbitOK191_1Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
