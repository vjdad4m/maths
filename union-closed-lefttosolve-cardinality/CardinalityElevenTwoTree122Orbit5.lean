import CardinalityElevenTwoTree122Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK122_5_0 : ∀ q∈elevenTwoWires122_5_0, orbitChoiceFast elevenTwoShape122 elevenTwoFix122_5 28 q := by decide +kernel
private theorem elevenTwoOrbitOK122_5_1 : ∀ q∈elevenTwoWires122_5_1, orbitChoiceFast elevenTwoShape122 elevenTwoFix122_5 28 q := by decide +kernel
private theorem elevenTwoOrbitOK122_5Suffix0 : ∀ q∈elevenTwoWires122_5Suffix0, orbitChoiceFast elevenTwoShape122 elevenTwoFix122_5 28 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape122 elevenTwoFix122_5 28 q) elevenTwoWires122_5_0 elevenTwoWires122_5_1 elevenTwoOrbitOK122_5_0 elevenTwoOrbitOK122_5_1

theorem elevenTwoOrbitOK122_5 : ∀ q∈elevenTwoWires122_5, orbitChoiceValid elevenTwoShape122 elevenTwoFix122_5 28 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape122 elevenTwoFix122_5 28 q (by decide +kernel) (elevenTwoOrbitOK122_5Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
