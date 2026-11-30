import CardinalityElevenTwoTree121Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK121_1_0 : ∀ q∈elevenTwoWires121_1_0, orbitChoiceFast elevenTwoShape121 elevenTwoFix121_1 28 q := by decide +kernel
private theorem elevenTwoOrbitOK121_1_1 : ∀ q∈elevenTwoWires121_1_1, orbitChoiceFast elevenTwoShape121 elevenTwoFix121_1 28 q := by decide +kernel
private theorem elevenTwoOrbitOK121_1Suffix0 : ∀ q∈elevenTwoWires121_1Suffix0, orbitChoiceFast elevenTwoShape121 elevenTwoFix121_1 28 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape121 elevenTwoFix121_1 28 q) elevenTwoWires121_1_0 elevenTwoWires121_1_1 elevenTwoOrbitOK121_1_0 elevenTwoOrbitOK121_1_1

theorem elevenTwoOrbitOK121_1 : ∀ q∈elevenTwoWires121_1, orbitChoiceValid elevenTwoShape121 elevenTwoFix121_1 28 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape121 elevenTwoFix121_1 28 q (by decide +kernel) (elevenTwoOrbitOK121_1Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
