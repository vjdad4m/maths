import CardinalityElevenTwoTree172Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK172_12_0 : ∀ q∈elevenTwoWires172_12_0, orbitChoiceFast elevenTwoShape172 elevenTwoFix172_12 200 q := by decide +kernel
private theorem elevenTwoOrbitOK172_12_1 : ∀ q∈elevenTwoWires172_12_1, orbitChoiceFast elevenTwoShape172 elevenTwoFix172_12 200 q := by decide +kernel
private theorem elevenTwoOrbitOK172_12_2 : ∀ q∈elevenTwoWires172_12_2, orbitChoiceFast elevenTwoShape172 elevenTwoFix172_12 200 q := by decide +kernel
private theorem elevenTwoOrbitOK172_12_3 : ∀ q∈elevenTwoWires172_12_3, orbitChoiceFast elevenTwoShape172 elevenTwoFix172_12 200 q := by decide +kernel
private theorem elevenTwoOrbitOK172_12Suffix2 : ∀ q∈elevenTwoWires172_12Suffix2, orbitChoiceFast elevenTwoShape172 elevenTwoFix172_12 200 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape172 elevenTwoFix172_12 200 q) elevenTwoWires172_12_2 elevenTwoWires172_12_3 elevenTwoOrbitOK172_12_2 elevenTwoOrbitOK172_12_3
private theorem elevenTwoOrbitOK172_12Suffix1 : ∀ q∈elevenTwoWires172_12Suffix1, orbitChoiceFast elevenTwoShape172 elevenTwoFix172_12 200 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape172 elevenTwoFix172_12 200 q) elevenTwoWires172_12_1 elevenTwoWires172_12Suffix2 elevenTwoOrbitOK172_12_1 elevenTwoOrbitOK172_12Suffix2
private theorem elevenTwoOrbitOK172_12Suffix0 : ∀ q∈elevenTwoWires172_12Suffix0, orbitChoiceFast elevenTwoShape172 elevenTwoFix172_12 200 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape172 elevenTwoFix172_12 200 q) elevenTwoWires172_12_0 elevenTwoWires172_12Suffix1 elevenTwoOrbitOK172_12_0 elevenTwoOrbitOK172_12Suffix1

theorem elevenTwoOrbitOK172_12 : ∀ q∈elevenTwoWires172_12, orbitChoiceValid elevenTwoShape172 elevenTwoFix172_12 200 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape172 elevenTwoFix172_12 200 q (by decide +kernel) (elevenTwoOrbitOK172_12Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
