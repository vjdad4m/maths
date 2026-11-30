import CardinalityElevenTwoTree33Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK33_1_0 : ∀ q∈elevenTwoWires33_1_0, orbitChoiceFast elevenTwoShape33 elevenTwoFix33_1 113 q := by decide +kernel
private theorem elevenTwoOrbitOK33_1_1 : ∀ q∈elevenTwoWires33_1_1, orbitChoiceFast elevenTwoShape33 elevenTwoFix33_1 113 q := by decide +kernel
private theorem elevenTwoOrbitOK33_1_2 : ∀ q∈elevenTwoWires33_1_2, orbitChoiceFast elevenTwoShape33 elevenTwoFix33_1 113 q := by decide +kernel
private theorem elevenTwoOrbitOK33_1_3 : ∀ q∈elevenTwoWires33_1_3, orbitChoiceFast elevenTwoShape33 elevenTwoFix33_1 113 q := by decide +kernel
private theorem elevenTwoOrbitOK33_1_4 : ∀ q∈elevenTwoWires33_1_4, orbitChoiceFast elevenTwoShape33 elevenTwoFix33_1 113 q := by decide +kernel
private theorem elevenTwoOrbitOK33_1_5 : ∀ q∈elevenTwoWires33_1_5, orbitChoiceFast elevenTwoShape33 elevenTwoFix33_1 113 q := by decide +kernel
private theorem elevenTwoOrbitOK33_1_6 : ∀ q∈elevenTwoWires33_1_6, orbitChoiceFast elevenTwoShape33 elevenTwoFix33_1 113 q := by decide +kernel
private theorem elevenTwoOrbitOK33_1_7 : ∀ q∈elevenTwoWires33_1_7, orbitChoiceFast elevenTwoShape33 elevenTwoFix33_1 113 q := by decide +kernel
private theorem elevenTwoOrbitOK33_1_8 : ∀ q∈elevenTwoWires33_1_8, orbitChoiceFast elevenTwoShape33 elevenTwoFix33_1 113 q := by decide +kernel
private theorem elevenTwoOrbitOK33_1Suffix7 : ∀ q∈elevenTwoWires33_1Suffix7, orbitChoiceFast elevenTwoShape33 elevenTwoFix33_1 113 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape33 elevenTwoFix33_1 113 q) elevenTwoWires33_1_7 elevenTwoWires33_1_8 elevenTwoOrbitOK33_1_7 elevenTwoOrbitOK33_1_8
private theorem elevenTwoOrbitOK33_1Suffix6 : ∀ q∈elevenTwoWires33_1Suffix6, orbitChoiceFast elevenTwoShape33 elevenTwoFix33_1 113 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape33 elevenTwoFix33_1 113 q) elevenTwoWires33_1_6 elevenTwoWires33_1Suffix7 elevenTwoOrbitOK33_1_6 elevenTwoOrbitOK33_1Suffix7
private theorem elevenTwoOrbitOK33_1Suffix5 : ∀ q∈elevenTwoWires33_1Suffix5, orbitChoiceFast elevenTwoShape33 elevenTwoFix33_1 113 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape33 elevenTwoFix33_1 113 q) elevenTwoWires33_1_5 elevenTwoWires33_1Suffix6 elevenTwoOrbitOK33_1_5 elevenTwoOrbitOK33_1Suffix6
private theorem elevenTwoOrbitOK33_1Suffix4 : ∀ q∈elevenTwoWires33_1Suffix4, orbitChoiceFast elevenTwoShape33 elevenTwoFix33_1 113 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape33 elevenTwoFix33_1 113 q) elevenTwoWires33_1_4 elevenTwoWires33_1Suffix5 elevenTwoOrbitOK33_1_4 elevenTwoOrbitOK33_1Suffix5
private theorem elevenTwoOrbitOK33_1Suffix3 : ∀ q∈elevenTwoWires33_1Suffix3, orbitChoiceFast elevenTwoShape33 elevenTwoFix33_1 113 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape33 elevenTwoFix33_1 113 q) elevenTwoWires33_1_3 elevenTwoWires33_1Suffix4 elevenTwoOrbitOK33_1_3 elevenTwoOrbitOK33_1Suffix4
private theorem elevenTwoOrbitOK33_1Suffix2 : ∀ q∈elevenTwoWires33_1Suffix2, orbitChoiceFast elevenTwoShape33 elevenTwoFix33_1 113 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape33 elevenTwoFix33_1 113 q) elevenTwoWires33_1_2 elevenTwoWires33_1Suffix3 elevenTwoOrbitOK33_1_2 elevenTwoOrbitOK33_1Suffix3
private theorem elevenTwoOrbitOK33_1Suffix1 : ∀ q∈elevenTwoWires33_1Suffix1, orbitChoiceFast elevenTwoShape33 elevenTwoFix33_1 113 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape33 elevenTwoFix33_1 113 q) elevenTwoWires33_1_1 elevenTwoWires33_1Suffix2 elevenTwoOrbitOK33_1_1 elevenTwoOrbitOK33_1Suffix2
private theorem elevenTwoOrbitOK33_1Suffix0 : ∀ q∈elevenTwoWires33_1Suffix0, orbitChoiceFast elevenTwoShape33 elevenTwoFix33_1 113 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape33 elevenTwoFix33_1 113 q) elevenTwoWires33_1_0 elevenTwoWires33_1Suffix1 elevenTwoOrbitOK33_1_0 elevenTwoOrbitOK33_1Suffix1

theorem elevenTwoOrbitOK33_1 : ∀ q∈elevenTwoWires33_1, orbitChoiceValid elevenTwoShape33 elevenTwoFix33_1 113 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape33 elevenTwoFix33_1 113 q (by decide +kernel) (elevenTwoOrbitOK33_1Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
