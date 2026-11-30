import CardinalityElevenTwoTree33Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK33_13_0 : ∀ q∈elevenTwoWires33_13_0, orbitChoiceFast elevenTwoShape33 elevenTwoFix33_13 432 q := by decide +kernel
private theorem elevenTwoOrbitOK33_13_1 : ∀ q∈elevenTwoWires33_13_1, orbitChoiceFast elevenTwoShape33 elevenTwoFix33_13 432 q := by decide +kernel
private theorem elevenTwoOrbitOK33_13_2 : ∀ q∈elevenTwoWires33_13_2, orbitChoiceFast elevenTwoShape33 elevenTwoFix33_13 432 q := by decide +kernel
private theorem elevenTwoOrbitOK33_13Suffix1 : ∀ q∈elevenTwoWires33_13Suffix1, orbitChoiceFast elevenTwoShape33 elevenTwoFix33_13 432 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape33 elevenTwoFix33_13 432 q) elevenTwoWires33_13_1 elevenTwoWires33_13_2 elevenTwoOrbitOK33_13_1 elevenTwoOrbitOK33_13_2
private theorem elevenTwoOrbitOK33_13Suffix0 : ∀ q∈elevenTwoWires33_13Suffix0, orbitChoiceFast elevenTwoShape33 elevenTwoFix33_13 432 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape33 elevenTwoFix33_13 432 q) elevenTwoWires33_13_0 elevenTwoWires33_13Suffix1 elevenTwoOrbitOK33_13_0 elevenTwoOrbitOK33_13Suffix1

theorem elevenTwoOrbitOK33_13 : ∀ q∈elevenTwoWires33_13, orbitChoiceValid elevenTwoShape33 elevenTwoFix33_13 432 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape33 elevenTwoFix33_13 432 q (by decide +kernel) (elevenTwoOrbitOK33_13Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
