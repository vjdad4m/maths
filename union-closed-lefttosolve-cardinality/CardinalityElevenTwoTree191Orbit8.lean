import CardinalityElevenTwoTree191Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK191_8_0 : ∀ q∈elevenTwoWires191_8_0, orbitChoiceFast elevenTwoShape191 elevenTwoFix191_8 330 q := by decide +kernel
private theorem elevenTwoOrbitOK191_8_1 : ∀ q∈elevenTwoWires191_8_1, orbitChoiceFast elevenTwoShape191 elevenTwoFix191_8 330 q := by decide +kernel
private theorem elevenTwoOrbitOK191_8_2 : ∀ q∈elevenTwoWires191_8_2, orbitChoiceFast elevenTwoShape191 elevenTwoFix191_8 330 q := by decide +kernel
private theorem elevenTwoOrbitOK191_8Suffix1 : ∀ q∈elevenTwoWires191_8Suffix1, orbitChoiceFast elevenTwoShape191 elevenTwoFix191_8 330 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape191 elevenTwoFix191_8 330 q) elevenTwoWires191_8_1 elevenTwoWires191_8_2 elevenTwoOrbitOK191_8_1 elevenTwoOrbitOK191_8_2
private theorem elevenTwoOrbitOK191_8Suffix0 : ∀ q∈elevenTwoWires191_8Suffix0, orbitChoiceFast elevenTwoShape191 elevenTwoFix191_8 330 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape191 elevenTwoFix191_8 330 q) elevenTwoWires191_8_0 elevenTwoWires191_8Suffix1 elevenTwoOrbitOK191_8_0 elevenTwoOrbitOK191_8Suffix1

theorem elevenTwoOrbitOK191_8 : ∀ q∈elevenTwoWires191_8, orbitChoiceValid elevenTwoShape191 elevenTwoFix191_8 330 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape191 elevenTwoFix191_8 330 q (by decide +kernel) (elevenTwoOrbitOK191_8Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
