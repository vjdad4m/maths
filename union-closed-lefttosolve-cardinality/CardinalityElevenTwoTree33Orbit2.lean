import CardinalityElevenTwoTree33Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK33_2_0 : ∀ q∈elevenTwoWires33_2_0, orbitChoiceFast elevenTwoShape33 elevenTwoFix33_2 49 q := by decide +kernel
private theorem elevenTwoOrbitOK33_2_1 : ∀ q∈elevenTwoWires33_2_1, orbitChoiceFast elevenTwoShape33 elevenTwoFix33_2 49 q := by decide +kernel
private theorem elevenTwoOrbitOK33_2_2 : ∀ q∈elevenTwoWires33_2_2, orbitChoiceFast elevenTwoShape33 elevenTwoFix33_2 49 q := by decide +kernel
private theorem elevenTwoOrbitOK33_2_3 : ∀ q∈elevenTwoWires33_2_3, orbitChoiceFast elevenTwoShape33 elevenTwoFix33_2 49 q := by decide +kernel
private theorem elevenTwoOrbitOK33_2_4 : ∀ q∈elevenTwoWires33_2_4, orbitChoiceFast elevenTwoShape33 elevenTwoFix33_2 49 q := by decide +kernel
private theorem elevenTwoOrbitOK33_2_5 : ∀ q∈elevenTwoWires33_2_5, orbitChoiceFast elevenTwoShape33 elevenTwoFix33_2 49 q := by decide +kernel
private theorem elevenTwoOrbitOK33_2Suffix4 : ∀ q∈elevenTwoWires33_2Suffix4, orbitChoiceFast elevenTwoShape33 elevenTwoFix33_2 49 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape33 elevenTwoFix33_2 49 q) elevenTwoWires33_2_4 elevenTwoWires33_2_5 elevenTwoOrbitOK33_2_4 elevenTwoOrbitOK33_2_5
private theorem elevenTwoOrbitOK33_2Suffix3 : ∀ q∈elevenTwoWires33_2Suffix3, orbitChoiceFast elevenTwoShape33 elevenTwoFix33_2 49 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape33 elevenTwoFix33_2 49 q) elevenTwoWires33_2_3 elevenTwoWires33_2Suffix4 elevenTwoOrbitOK33_2_3 elevenTwoOrbitOK33_2Suffix4
private theorem elevenTwoOrbitOK33_2Suffix2 : ∀ q∈elevenTwoWires33_2Suffix2, orbitChoiceFast elevenTwoShape33 elevenTwoFix33_2 49 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape33 elevenTwoFix33_2 49 q) elevenTwoWires33_2_2 elevenTwoWires33_2Suffix3 elevenTwoOrbitOK33_2_2 elevenTwoOrbitOK33_2Suffix3
private theorem elevenTwoOrbitOK33_2Suffix1 : ∀ q∈elevenTwoWires33_2Suffix1, orbitChoiceFast elevenTwoShape33 elevenTwoFix33_2 49 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape33 elevenTwoFix33_2 49 q) elevenTwoWires33_2_1 elevenTwoWires33_2Suffix2 elevenTwoOrbitOK33_2_1 elevenTwoOrbitOK33_2Suffix2
private theorem elevenTwoOrbitOK33_2Suffix0 : ∀ q∈elevenTwoWires33_2Suffix0, orbitChoiceFast elevenTwoShape33 elevenTwoFix33_2 49 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape33 elevenTwoFix33_2 49 q) elevenTwoWires33_2_0 elevenTwoWires33_2Suffix1 elevenTwoOrbitOK33_2_0 elevenTwoOrbitOK33_2Suffix1

theorem elevenTwoOrbitOK33_2 : ∀ q∈elevenTwoWires33_2, orbitChoiceValid elevenTwoShape33 elevenTwoFix33_2 49 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape33 elevenTwoFix33_2 49 q (by decide +kernel) (elevenTwoOrbitOK33_2Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
