import CardinalityElevenTwoTree191Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK191_10_0 : ∀ q∈elevenTwoWires191_10_0, orbitChoiceFast elevenTwoShape191 elevenTwoFix191_10 266 q := by decide +kernel
private theorem elevenTwoOrbitOK191_10_1 : ∀ q∈elevenTwoWires191_10_1, orbitChoiceFast elevenTwoShape191 elevenTwoFix191_10 266 q := by decide +kernel
private theorem elevenTwoOrbitOK191_10Suffix0 : ∀ q∈elevenTwoWires191_10Suffix0, orbitChoiceFast elevenTwoShape191 elevenTwoFix191_10 266 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape191 elevenTwoFix191_10 266 q) elevenTwoWires191_10_0 elevenTwoWires191_10_1 elevenTwoOrbitOK191_10_0 elevenTwoOrbitOK191_10_1

theorem elevenTwoOrbitOK191_10 : ∀ q∈elevenTwoWires191_10, orbitChoiceValid elevenTwoShape191 elevenTwoFix191_10 266 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape191 elevenTwoFix191_10 266 q (by decide +kernel) (elevenTwoOrbitOK191_10Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
