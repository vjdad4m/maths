import CardinalityElevenTwoTree191Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK191_4_0 : ∀ q∈elevenTwoWires191_4_0, orbitChoiceFast elevenTwoShape191 elevenTwoFix191_4 70 q := by decide +kernel
private theorem elevenTwoOrbitOK191_4_1 : ∀ q∈elevenTwoWires191_4_1, orbitChoiceFast elevenTwoShape191 elevenTwoFix191_4 70 q := by decide +kernel
private theorem elevenTwoOrbitOK191_4_2 : ∀ q∈elevenTwoWires191_4_2, orbitChoiceFast elevenTwoShape191 elevenTwoFix191_4 70 q := by decide +kernel
private theorem elevenTwoOrbitOK191_4_3 : ∀ q∈elevenTwoWires191_4_3, orbitChoiceFast elevenTwoShape191 elevenTwoFix191_4 70 q := by decide +kernel
private theorem elevenTwoOrbitOK191_4Suffix2 : ∀ q∈elevenTwoWires191_4Suffix2, orbitChoiceFast elevenTwoShape191 elevenTwoFix191_4 70 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape191 elevenTwoFix191_4 70 q) elevenTwoWires191_4_2 elevenTwoWires191_4_3 elevenTwoOrbitOK191_4_2 elevenTwoOrbitOK191_4_3
private theorem elevenTwoOrbitOK191_4Suffix1 : ∀ q∈elevenTwoWires191_4Suffix1, orbitChoiceFast elevenTwoShape191 elevenTwoFix191_4 70 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape191 elevenTwoFix191_4 70 q) elevenTwoWires191_4_1 elevenTwoWires191_4Suffix2 elevenTwoOrbitOK191_4_1 elevenTwoOrbitOK191_4Suffix2
private theorem elevenTwoOrbitOK191_4Suffix0 : ∀ q∈elevenTwoWires191_4Suffix0, orbitChoiceFast elevenTwoShape191 elevenTwoFix191_4 70 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape191 elevenTwoFix191_4 70 q) elevenTwoWires191_4_0 elevenTwoWires191_4Suffix1 elevenTwoOrbitOK191_4_0 elevenTwoOrbitOK191_4Suffix1

theorem elevenTwoOrbitOK191_4 : ∀ q∈elevenTwoWires191_4, orbitChoiceValid elevenTwoShape191 elevenTwoFix191_4 70 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape191 elevenTwoFix191_4 70 q (by decide +kernel) (elevenTwoOrbitOK191_4Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
