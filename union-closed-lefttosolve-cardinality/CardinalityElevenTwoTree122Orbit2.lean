import CardinalityElevenTwoTree122Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK122_2_0 : ∀ q∈elevenTwoWires122_2_0, orbitChoiceFast elevenTwoShape122 elevenTwoFix122_2 517 q := by decide +kernel
private theorem elevenTwoOrbitOK122_2_1 : ∀ q∈elevenTwoWires122_2_1, orbitChoiceFast elevenTwoShape122 elevenTwoFix122_2 517 q := by decide +kernel
private theorem elevenTwoOrbitOK122_2Suffix0 : ∀ q∈elevenTwoWires122_2Suffix0, orbitChoiceFast elevenTwoShape122 elevenTwoFix122_2 517 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape122 elevenTwoFix122_2 517 q) elevenTwoWires122_2_0 elevenTwoWires122_2_1 elevenTwoOrbitOK122_2_0 elevenTwoOrbitOK122_2_1

theorem elevenTwoOrbitOK122_2 : ∀ q∈elevenTwoWires122_2, orbitChoiceValid elevenTwoShape122 elevenTwoFix122_2 517 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape122 elevenTwoFix122_2 517 q (by decide +kernel) (elevenTwoOrbitOK122_2Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
