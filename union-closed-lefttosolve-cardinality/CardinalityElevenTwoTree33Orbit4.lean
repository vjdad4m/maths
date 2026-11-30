import CardinalityElevenTwoTree33Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK33_4_0 : ∀ q∈elevenTwoWires33_4_0, orbitChoiceFast elevenTwoShape33 elevenTwoFix33_4 240 q := by decide +kernel
private theorem elevenTwoOrbitOK33_4_1 : ∀ q∈elevenTwoWires33_4_1, orbitChoiceFast elevenTwoShape33 elevenTwoFix33_4 240 q := by decide +kernel
private theorem elevenTwoOrbitOK33_4_2 : ∀ q∈elevenTwoWires33_4_2, orbitChoiceFast elevenTwoShape33 elevenTwoFix33_4 240 q := by decide +kernel
private theorem elevenTwoOrbitOK33_4_3 : ∀ q∈elevenTwoWires33_4_3, orbitChoiceFast elevenTwoShape33 elevenTwoFix33_4 240 q := by decide +kernel
private theorem elevenTwoOrbitOK33_4_4 : ∀ q∈elevenTwoWires33_4_4, orbitChoiceFast elevenTwoShape33 elevenTwoFix33_4 240 q := by decide +kernel
private theorem elevenTwoOrbitOK33_4Suffix3 : ∀ q∈elevenTwoWires33_4Suffix3, orbitChoiceFast elevenTwoShape33 elevenTwoFix33_4 240 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape33 elevenTwoFix33_4 240 q) elevenTwoWires33_4_3 elevenTwoWires33_4_4 elevenTwoOrbitOK33_4_3 elevenTwoOrbitOK33_4_4
private theorem elevenTwoOrbitOK33_4Suffix2 : ∀ q∈elevenTwoWires33_4Suffix2, orbitChoiceFast elevenTwoShape33 elevenTwoFix33_4 240 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape33 elevenTwoFix33_4 240 q) elevenTwoWires33_4_2 elevenTwoWires33_4Suffix3 elevenTwoOrbitOK33_4_2 elevenTwoOrbitOK33_4Suffix3
private theorem elevenTwoOrbitOK33_4Suffix1 : ∀ q∈elevenTwoWires33_4Suffix1, orbitChoiceFast elevenTwoShape33 elevenTwoFix33_4 240 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape33 elevenTwoFix33_4 240 q) elevenTwoWires33_4_1 elevenTwoWires33_4Suffix2 elevenTwoOrbitOK33_4_1 elevenTwoOrbitOK33_4Suffix2
private theorem elevenTwoOrbitOK33_4Suffix0 : ∀ q∈elevenTwoWires33_4Suffix0, orbitChoiceFast elevenTwoShape33 elevenTwoFix33_4 240 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape33 elevenTwoFix33_4 240 q) elevenTwoWires33_4_0 elevenTwoWires33_4Suffix1 elevenTwoOrbitOK33_4_0 elevenTwoOrbitOK33_4Suffix1

theorem elevenTwoOrbitOK33_4 : ∀ q∈elevenTwoWires33_4, orbitChoiceValid elevenTwoShape33 elevenTwoFix33_4 240 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape33 elevenTwoFix33_4 240 q (by decide +kernel) (elevenTwoOrbitOK33_4Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
