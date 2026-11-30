import CardinalityElevenTwoTree191Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK191_15_0 : ∀ q∈elevenTwoWires191_15_0, orbitChoiceFast elevenTwoShape191 elevenTwoFix191_15 324 q := by decide +kernel
private theorem elevenTwoOrbitOK191_15_1 : ∀ q∈elevenTwoWires191_15_1, orbitChoiceFast elevenTwoShape191 elevenTwoFix191_15 324 q := by decide +kernel
private theorem elevenTwoOrbitOK191_15_2 : ∀ q∈elevenTwoWires191_15_2, orbitChoiceFast elevenTwoShape191 elevenTwoFix191_15 324 q := by decide +kernel
private theorem elevenTwoOrbitOK191_15Suffix1 : ∀ q∈elevenTwoWires191_15Suffix1, orbitChoiceFast elevenTwoShape191 elevenTwoFix191_15 324 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape191 elevenTwoFix191_15 324 q) elevenTwoWires191_15_1 elevenTwoWires191_15_2 elevenTwoOrbitOK191_15_1 elevenTwoOrbitOK191_15_2
private theorem elevenTwoOrbitOK191_15Suffix0 : ∀ q∈elevenTwoWires191_15Suffix0, orbitChoiceFast elevenTwoShape191 elevenTwoFix191_15 324 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape191 elevenTwoFix191_15 324 q) elevenTwoWires191_15_0 elevenTwoWires191_15Suffix1 elevenTwoOrbitOK191_15_0 elevenTwoOrbitOK191_15Suffix1

theorem elevenTwoOrbitOK191_15 : ∀ q∈elevenTwoWires191_15, orbitChoiceValid elevenTwoShape191 elevenTwoFix191_15 324 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape191 elevenTwoFix191_15 324 q (by decide +kernel) (elevenTwoOrbitOK191_15Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
