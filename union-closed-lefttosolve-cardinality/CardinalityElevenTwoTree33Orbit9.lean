import CardinalityElevenTwoTree33Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK33_9_0 : ∀ q∈elevenTwoWires33_9_0, orbitChoiceFast elevenTwoShape33 elevenTwoFix33_9 400 q := by decide +kernel
private theorem elevenTwoOrbitOK33_9_1 : ∀ q∈elevenTwoWires33_9_1, orbitChoiceFast elevenTwoShape33 elevenTwoFix33_9 400 q := by decide +kernel
private theorem elevenTwoOrbitOK33_9_2 : ∀ q∈elevenTwoWires33_9_2, orbitChoiceFast elevenTwoShape33 elevenTwoFix33_9 400 q := by decide +kernel
private theorem elevenTwoOrbitOK33_9Suffix1 : ∀ q∈elevenTwoWires33_9Suffix1, orbitChoiceFast elevenTwoShape33 elevenTwoFix33_9 400 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape33 elevenTwoFix33_9 400 q) elevenTwoWires33_9_1 elevenTwoWires33_9_2 elevenTwoOrbitOK33_9_1 elevenTwoOrbitOK33_9_2
private theorem elevenTwoOrbitOK33_9Suffix0 : ∀ q∈elevenTwoWires33_9Suffix0, orbitChoiceFast elevenTwoShape33 elevenTwoFix33_9 400 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape33 elevenTwoFix33_9 400 q) elevenTwoWires33_9_0 elevenTwoWires33_9Suffix1 elevenTwoOrbitOK33_9_0 elevenTwoOrbitOK33_9Suffix1

theorem elevenTwoOrbitOK33_9 : ∀ q∈elevenTwoWires33_9, orbitChoiceValid elevenTwoShape33 elevenTwoFix33_9 400 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape33 elevenTwoFix33_9 400 q (by decide +kernel) (elevenTwoOrbitOK33_9Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
