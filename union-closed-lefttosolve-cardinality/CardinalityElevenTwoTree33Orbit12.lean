import CardinalityElevenTwoTree33Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK33_12_0 : ∀ q∈elevenTwoWires33_12_0, orbitChoiceFast elevenTwoShape33 elevenTwoFix33_12 176 q := by decide +kernel
private theorem elevenTwoOrbitOK33_12_1 : ∀ q∈elevenTwoWires33_12_1, orbitChoiceFast elevenTwoShape33 elevenTwoFix33_12 176 q := by decide +kernel
private theorem elevenTwoOrbitOK33_12Suffix0 : ∀ q∈elevenTwoWires33_12Suffix0, orbitChoiceFast elevenTwoShape33 elevenTwoFix33_12 176 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape33 elevenTwoFix33_12 176 q) elevenTwoWires33_12_0 elevenTwoWires33_12_1 elevenTwoOrbitOK33_12_0 elevenTwoOrbitOK33_12_1

theorem elevenTwoOrbitOK33_12 : ∀ q∈elevenTwoWires33_12, orbitChoiceValid elevenTwoShape33 elevenTwoFix33_12 176 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape33 elevenTwoFix33_12 176 q (by decide +kernel) (elevenTwoOrbitOK33_12Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
