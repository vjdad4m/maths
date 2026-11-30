import CardinalityElevenTwoTree191Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK191_3_0 : ∀ q∈elevenTwoWires191_3_0, orbitChoiceFast elevenTwoShape191 elevenTwoFix191_3 450 q := by decide +kernel
private theorem elevenTwoOrbitOK191_3_1 : ∀ q∈elevenTwoWires191_3_1, orbitChoiceFast elevenTwoShape191 elevenTwoFix191_3 450 q := by decide +kernel
private theorem elevenTwoOrbitOK191_3_2 : ∀ q∈elevenTwoWires191_3_2, orbitChoiceFast elevenTwoShape191 elevenTwoFix191_3 450 q := by decide +kernel
private theorem elevenTwoOrbitOK191_3_3 : ∀ q∈elevenTwoWires191_3_3, orbitChoiceFast elevenTwoShape191 elevenTwoFix191_3 450 q := by decide +kernel
private theorem elevenTwoOrbitOK191_3_4 : ∀ q∈elevenTwoWires191_3_4, orbitChoiceFast elevenTwoShape191 elevenTwoFix191_3 450 q := by decide +kernel
private theorem elevenTwoOrbitOK191_3Suffix3 : ∀ q∈elevenTwoWires191_3Suffix3, orbitChoiceFast elevenTwoShape191 elevenTwoFix191_3 450 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape191 elevenTwoFix191_3 450 q) elevenTwoWires191_3_3 elevenTwoWires191_3_4 elevenTwoOrbitOK191_3_3 elevenTwoOrbitOK191_3_4
private theorem elevenTwoOrbitOK191_3Suffix2 : ∀ q∈elevenTwoWires191_3Suffix2, orbitChoiceFast elevenTwoShape191 elevenTwoFix191_3 450 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape191 elevenTwoFix191_3 450 q) elevenTwoWires191_3_2 elevenTwoWires191_3Suffix3 elevenTwoOrbitOK191_3_2 elevenTwoOrbitOK191_3Suffix3
private theorem elevenTwoOrbitOK191_3Suffix1 : ∀ q∈elevenTwoWires191_3Suffix1, orbitChoiceFast elevenTwoShape191 elevenTwoFix191_3 450 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape191 elevenTwoFix191_3 450 q) elevenTwoWires191_3_1 elevenTwoWires191_3Suffix2 elevenTwoOrbitOK191_3_1 elevenTwoOrbitOK191_3Suffix2
private theorem elevenTwoOrbitOK191_3Suffix0 : ∀ q∈elevenTwoWires191_3Suffix0, orbitChoiceFast elevenTwoShape191 elevenTwoFix191_3 450 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape191 elevenTwoFix191_3 450 q) elevenTwoWires191_3_0 elevenTwoWires191_3Suffix1 elevenTwoOrbitOK191_3_0 elevenTwoOrbitOK191_3Suffix1

theorem elevenTwoOrbitOK191_3 : ∀ q∈elevenTwoWires191_3, orbitChoiceValid elevenTwoShape191 elevenTwoFix191_3 450 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape191 elevenTwoFix191_3 450 q (by decide +kernel) (elevenTwoOrbitOK191_3Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
