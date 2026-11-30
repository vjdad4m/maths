import CardinalityElevenTwoTree191Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK191_16_0 : ∀ q∈elevenTwoWires191_16_0, orbitChoiceFast elevenTwoShape191 elevenTwoFix191_16 836 q := by decide +kernel
private theorem elevenTwoOrbitOK191_16_1 : ∀ q∈elevenTwoWires191_16_1, orbitChoiceFast elevenTwoShape191 elevenTwoFix191_16 836 q := by decide +kernel
private theorem elevenTwoOrbitOK191_16_2 : ∀ q∈elevenTwoWires191_16_2, orbitChoiceFast elevenTwoShape191 elevenTwoFix191_16 836 q := by decide +kernel
private theorem elevenTwoOrbitOK191_16Suffix1 : ∀ q∈elevenTwoWires191_16Suffix1, orbitChoiceFast elevenTwoShape191 elevenTwoFix191_16 836 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape191 elevenTwoFix191_16 836 q) elevenTwoWires191_16_1 elevenTwoWires191_16_2 elevenTwoOrbitOK191_16_1 elevenTwoOrbitOK191_16_2
private theorem elevenTwoOrbitOK191_16Suffix0 : ∀ q∈elevenTwoWires191_16Suffix0, orbitChoiceFast elevenTwoShape191 elevenTwoFix191_16 836 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape191 elevenTwoFix191_16 836 q) elevenTwoWires191_16_0 elevenTwoWires191_16Suffix1 elevenTwoOrbitOK191_16_0 elevenTwoOrbitOK191_16Suffix1

theorem elevenTwoOrbitOK191_16 : ∀ q∈elevenTwoWires191_16, orbitChoiceValid elevenTwoShape191 elevenTwoFix191_16 836 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape191 elevenTwoFix191_16 836 q (by decide +kernel) (elevenTwoOrbitOK191_16Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
