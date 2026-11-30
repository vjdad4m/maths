import CardinalityElevenTwoTree33Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK33_11_0 : ∀ q∈elevenTwoWires33_11_0, orbitChoiceFast elevenTwoShape33 elevenTwoFix33_11 146 q := by decide +kernel
private theorem elevenTwoOrbitOK33_11_1 : ∀ q∈elevenTwoWires33_11_1, orbitChoiceFast elevenTwoShape33 elevenTwoFix33_11 146 q := by decide +kernel
private theorem elevenTwoOrbitOK33_11Suffix0 : ∀ q∈elevenTwoWires33_11Suffix0, orbitChoiceFast elevenTwoShape33 elevenTwoFix33_11 146 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape33 elevenTwoFix33_11 146 q) elevenTwoWires33_11_0 elevenTwoWires33_11_1 elevenTwoOrbitOK33_11_0 elevenTwoOrbitOK33_11_1

theorem elevenTwoOrbitOK33_11 : ∀ q∈elevenTwoWires33_11, orbitChoiceValid elevenTwoShape33 elevenTwoFix33_11 146 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape33 elevenTwoFix33_11 146 q (by decide +kernel) (elevenTwoOrbitOK33_11Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
