import CardinalityElevenTwoTree191Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK191_17_0 : ∀ q∈elevenTwoWires191_17_0, orbitChoiceFast elevenTwoShape191 elevenTwoFix191_17 332 q := by decide +kernel
private theorem elevenTwoOrbitOK191_17_1 : ∀ q∈elevenTwoWires191_17_1, orbitChoiceFast elevenTwoShape191 elevenTwoFix191_17 332 q := by decide +kernel
private theorem elevenTwoOrbitOK191_17_2 : ∀ q∈elevenTwoWires191_17_2, orbitChoiceFast elevenTwoShape191 elevenTwoFix191_17 332 q := by decide +kernel
private theorem elevenTwoOrbitOK191_17Suffix1 : ∀ q∈elevenTwoWires191_17Suffix1, orbitChoiceFast elevenTwoShape191 elevenTwoFix191_17 332 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape191 elevenTwoFix191_17 332 q) elevenTwoWires191_17_1 elevenTwoWires191_17_2 elevenTwoOrbitOK191_17_1 elevenTwoOrbitOK191_17_2
private theorem elevenTwoOrbitOK191_17Suffix0 : ∀ q∈elevenTwoWires191_17Suffix0, orbitChoiceFast elevenTwoShape191 elevenTwoFix191_17 332 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape191 elevenTwoFix191_17 332 q) elevenTwoWires191_17_0 elevenTwoWires191_17Suffix1 elevenTwoOrbitOK191_17_0 elevenTwoOrbitOK191_17Suffix1

theorem elevenTwoOrbitOK191_17 : ∀ q∈elevenTwoWires191_17, orbitChoiceValid elevenTwoShape191 elevenTwoFix191_17 332 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape191 elevenTwoFix191_17 332 q (by decide +kernel) (elevenTwoOrbitOK191_17Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
