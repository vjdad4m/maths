import CardinalityElevenTwoTree122Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK122_4_0 : ∀ q∈elevenTwoWires122_4_0, orbitChoiceFast elevenTwoShape122 elevenTwoFix122_4 540 q := by decide +kernel
private theorem elevenTwoOrbitOK122_4_1 : ∀ q∈elevenTwoWires122_4_1, orbitChoiceFast elevenTwoShape122 elevenTwoFix122_4 540 q := by decide +kernel
private theorem elevenTwoOrbitOK122_4_2 : ∀ q∈elevenTwoWires122_4_2, orbitChoiceFast elevenTwoShape122 elevenTwoFix122_4 540 q := by decide +kernel
private theorem elevenTwoOrbitOK122_4Suffix1 : ∀ q∈elevenTwoWires122_4Suffix1, orbitChoiceFast elevenTwoShape122 elevenTwoFix122_4 540 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape122 elevenTwoFix122_4 540 q) elevenTwoWires122_4_1 elevenTwoWires122_4_2 elevenTwoOrbitOK122_4_1 elevenTwoOrbitOK122_4_2
private theorem elevenTwoOrbitOK122_4Suffix0 : ∀ q∈elevenTwoWires122_4Suffix0, orbitChoiceFast elevenTwoShape122 elevenTwoFix122_4 540 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape122 elevenTwoFix122_4 540 q) elevenTwoWires122_4_0 elevenTwoWires122_4Suffix1 elevenTwoOrbitOK122_4_0 elevenTwoOrbitOK122_4Suffix1

theorem elevenTwoOrbitOK122_4 : ∀ q∈elevenTwoWires122_4, orbitChoiceValid elevenTwoShape122 elevenTwoFix122_4 540 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape122 elevenTwoFix122_4 540 q (by decide +kernel) (elevenTwoOrbitOK122_4Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
