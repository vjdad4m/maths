import CardinalityElevenTwoTree122Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK122_3_0 : ∀ q∈elevenTwoWires122_3_0, orbitChoiceFast elevenTwoShape122 elevenTwoFix122_3 525 q := by decide +kernel
private theorem elevenTwoOrbitOK122_3_1 : ∀ q∈elevenTwoWires122_3_1, orbitChoiceFast elevenTwoShape122 elevenTwoFix122_3 525 q := by decide +kernel
private theorem elevenTwoOrbitOK122_3_2 : ∀ q∈elevenTwoWires122_3_2, orbitChoiceFast elevenTwoShape122 elevenTwoFix122_3 525 q := by decide +kernel
private theorem elevenTwoOrbitOK122_3Suffix1 : ∀ q∈elevenTwoWires122_3Suffix1, orbitChoiceFast elevenTwoShape122 elevenTwoFix122_3 525 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape122 elevenTwoFix122_3 525 q) elevenTwoWires122_3_1 elevenTwoWires122_3_2 elevenTwoOrbitOK122_3_1 elevenTwoOrbitOK122_3_2
private theorem elevenTwoOrbitOK122_3Suffix0 : ∀ q∈elevenTwoWires122_3Suffix0, orbitChoiceFast elevenTwoShape122 elevenTwoFix122_3 525 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape122 elevenTwoFix122_3 525 q) elevenTwoWires122_3_0 elevenTwoWires122_3Suffix1 elevenTwoOrbitOK122_3_0 elevenTwoOrbitOK122_3Suffix1

theorem elevenTwoOrbitOK122_3 : ∀ q∈elevenTwoWires122_3, orbitChoiceValid elevenTwoShape122 elevenTwoFix122_3 525 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape122 elevenTwoFix122_3 525 q (by decide +kernel) (elevenTwoOrbitOK122_3Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
