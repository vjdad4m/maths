import CardinalityElevenTwoTree122Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK122_1_0 : ∀ q∈elevenTwoWires122_1_0, orbitChoiceFast elevenTwoShape122 elevenTwoFix122_1 524 q := by decide +kernel
private theorem elevenTwoOrbitOK122_1_1 : ∀ q∈elevenTwoWires122_1_1, orbitChoiceFast elevenTwoShape122 elevenTwoFix122_1 524 q := by decide +kernel
private theorem elevenTwoOrbitOK122_1_2 : ∀ q∈elevenTwoWires122_1_2, orbitChoiceFast elevenTwoShape122 elevenTwoFix122_1 524 q := by decide +kernel
private theorem elevenTwoOrbitOK122_1Suffix1 : ∀ q∈elevenTwoWires122_1Suffix1, orbitChoiceFast elevenTwoShape122 elevenTwoFix122_1 524 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape122 elevenTwoFix122_1 524 q) elevenTwoWires122_1_1 elevenTwoWires122_1_2 elevenTwoOrbitOK122_1_1 elevenTwoOrbitOK122_1_2
private theorem elevenTwoOrbitOK122_1Suffix0 : ∀ q∈elevenTwoWires122_1Suffix0, orbitChoiceFast elevenTwoShape122 elevenTwoFix122_1 524 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape122 elevenTwoFix122_1 524 q) elevenTwoWires122_1_0 elevenTwoWires122_1Suffix1 elevenTwoOrbitOK122_1_0 elevenTwoOrbitOK122_1Suffix1

theorem elevenTwoOrbitOK122_1 : ∀ q∈elevenTwoWires122_1, orbitChoiceValid elevenTwoShape122 elevenTwoFix122_1 524 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape122 elevenTwoFix122_1 524 q (by decide +kernel) (elevenTwoOrbitOK122_1Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
