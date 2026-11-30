import CardinalityElevenTwoTree33Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK33_10_0 : ∀ q∈elevenTwoWires33_10_0, orbitChoiceFast elevenTwoShape33 elevenTwoFix33_10 402 q := by decide +kernel
private theorem elevenTwoOrbitOK33_10_1 : ∀ q∈elevenTwoWires33_10_1, orbitChoiceFast elevenTwoShape33 elevenTwoFix33_10 402 q := by decide +kernel
private theorem elevenTwoOrbitOK33_10_2 : ∀ q∈elevenTwoWires33_10_2, orbitChoiceFast elevenTwoShape33 elevenTwoFix33_10 402 q := by decide +kernel
private theorem elevenTwoOrbitOK33_10Suffix1 : ∀ q∈elevenTwoWires33_10Suffix1, orbitChoiceFast elevenTwoShape33 elevenTwoFix33_10 402 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape33 elevenTwoFix33_10 402 q) elevenTwoWires33_10_1 elevenTwoWires33_10_2 elevenTwoOrbitOK33_10_1 elevenTwoOrbitOK33_10_2
private theorem elevenTwoOrbitOK33_10Suffix0 : ∀ q∈elevenTwoWires33_10Suffix0, orbitChoiceFast elevenTwoShape33 elevenTwoFix33_10 402 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape33 elevenTwoFix33_10 402 q) elevenTwoWires33_10_0 elevenTwoWires33_10Suffix1 elevenTwoOrbitOK33_10_0 elevenTwoOrbitOK33_10Suffix1

theorem elevenTwoOrbitOK33_10 : ∀ q∈elevenTwoWires33_10, orbitChoiceValid elevenTwoShape33 elevenTwoFix33_10 402 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape33 elevenTwoFix33_10 402 q (by decide +kernel) (elevenTwoOrbitOK33_10Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
