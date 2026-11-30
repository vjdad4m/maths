import CardinalityElevenTwoTree172Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK172_11_0 : ∀ q∈elevenTwoWires172_11_0, orbitChoiceFast elevenTwoShape172 elevenTwoFix172_11 456 q := by decide +kernel
private theorem elevenTwoOrbitOK172_11_1 : ∀ q∈elevenTwoWires172_11_1, orbitChoiceFast elevenTwoShape172 elevenTwoFix172_11 456 q := by decide +kernel
private theorem elevenTwoOrbitOK172_11_2 : ∀ q∈elevenTwoWires172_11_2, orbitChoiceFast elevenTwoShape172 elevenTwoFix172_11 456 q := by decide +kernel
private theorem elevenTwoOrbitOK172_11_3 : ∀ q∈elevenTwoWires172_11_3, orbitChoiceFast elevenTwoShape172 elevenTwoFix172_11 456 q := by decide +kernel
private theorem elevenTwoOrbitOK172_11Suffix2 : ∀ q∈elevenTwoWires172_11Suffix2, orbitChoiceFast elevenTwoShape172 elevenTwoFix172_11 456 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape172 elevenTwoFix172_11 456 q) elevenTwoWires172_11_2 elevenTwoWires172_11_3 elevenTwoOrbitOK172_11_2 elevenTwoOrbitOK172_11_3
private theorem elevenTwoOrbitOK172_11Suffix1 : ∀ q∈elevenTwoWires172_11Suffix1, orbitChoiceFast elevenTwoShape172 elevenTwoFix172_11 456 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape172 elevenTwoFix172_11 456 q) elevenTwoWires172_11_1 elevenTwoWires172_11Suffix2 elevenTwoOrbitOK172_11_1 elevenTwoOrbitOK172_11Suffix2
private theorem elevenTwoOrbitOK172_11Suffix0 : ∀ q∈elevenTwoWires172_11Suffix0, orbitChoiceFast elevenTwoShape172 elevenTwoFix172_11 456 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape172 elevenTwoFix172_11 456 q) elevenTwoWires172_11_0 elevenTwoWires172_11Suffix1 elevenTwoOrbitOK172_11_0 elevenTwoOrbitOK172_11Suffix1

theorem elevenTwoOrbitOK172_11 : ∀ q∈elevenTwoWires172_11, orbitChoiceValid elevenTwoShape172 elevenTwoFix172_11 456 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape172 elevenTwoFix172_11 456 q (by decide +kernel) (elevenTwoOrbitOK172_11Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
