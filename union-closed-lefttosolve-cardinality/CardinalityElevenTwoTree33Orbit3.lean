import CardinalityElevenTwoTree33Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK33_3_0 : ∀ q∈elevenTwoWires33_3_0, orbitChoiceFast elevenTwoShape33 elevenTwoFix33_3 112 q := by decide +kernel
private theorem elevenTwoOrbitOK33_3_1 : ∀ q∈elevenTwoWires33_3_1, orbitChoiceFast elevenTwoShape33 elevenTwoFix33_3 112 q := by decide +kernel
private theorem elevenTwoOrbitOK33_3_2 : ∀ q∈elevenTwoWires33_3_2, orbitChoiceFast elevenTwoShape33 elevenTwoFix33_3 112 q := by decide +kernel
private theorem elevenTwoOrbitOK33_3_3 : ∀ q∈elevenTwoWires33_3_3, orbitChoiceFast elevenTwoShape33 elevenTwoFix33_3 112 q := by decide +kernel
private theorem elevenTwoOrbitOK33_3_4 : ∀ q∈elevenTwoWires33_3_4, orbitChoiceFast elevenTwoShape33 elevenTwoFix33_3 112 q := by decide +kernel
private theorem elevenTwoOrbitOK33_3Suffix3 : ∀ q∈elevenTwoWires33_3Suffix3, orbitChoiceFast elevenTwoShape33 elevenTwoFix33_3 112 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape33 elevenTwoFix33_3 112 q) elevenTwoWires33_3_3 elevenTwoWires33_3_4 elevenTwoOrbitOK33_3_3 elevenTwoOrbitOK33_3_4
private theorem elevenTwoOrbitOK33_3Suffix2 : ∀ q∈elevenTwoWires33_3Suffix2, orbitChoiceFast elevenTwoShape33 elevenTwoFix33_3 112 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape33 elevenTwoFix33_3 112 q) elevenTwoWires33_3_2 elevenTwoWires33_3Suffix3 elevenTwoOrbitOK33_3_2 elevenTwoOrbitOK33_3Suffix3
private theorem elevenTwoOrbitOK33_3Suffix1 : ∀ q∈elevenTwoWires33_3Suffix1, orbitChoiceFast elevenTwoShape33 elevenTwoFix33_3 112 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape33 elevenTwoFix33_3 112 q) elevenTwoWires33_3_1 elevenTwoWires33_3Suffix2 elevenTwoOrbitOK33_3_1 elevenTwoOrbitOK33_3Suffix2
private theorem elevenTwoOrbitOK33_3Suffix0 : ∀ q∈elevenTwoWires33_3Suffix0, orbitChoiceFast elevenTwoShape33 elevenTwoFix33_3 112 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape33 elevenTwoFix33_3 112 q) elevenTwoWires33_3_0 elevenTwoWires33_3Suffix1 elevenTwoOrbitOK33_3_0 elevenTwoOrbitOK33_3Suffix1

theorem elevenTwoOrbitOK33_3 : ∀ q∈elevenTwoWires33_3, orbitChoiceValid elevenTwoShape33 elevenTwoFix33_3 112 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape33 elevenTwoFix33_3 112 q (by decide +kernel) (elevenTwoOrbitOK33_3Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
