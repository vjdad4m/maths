import CardinalityElevenTwoTree121Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK121_2_0 : ∀ q∈elevenTwoWires121_2_0, orbitChoiceFast elevenTwoShape121 elevenTwoFix121_2 13 q := by decide +kernel
private theorem elevenTwoOrbitOK121_2_1 : ∀ q∈elevenTwoWires121_2_1, orbitChoiceFast elevenTwoShape121 elevenTwoFix121_2 13 q := by decide +kernel
private theorem elevenTwoOrbitOK121_2Suffix0 : ∀ q∈elevenTwoWires121_2Suffix0, orbitChoiceFast elevenTwoShape121 elevenTwoFix121_2 13 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape121 elevenTwoFix121_2 13 q) elevenTwoWires121_2_0 elevenTwoWires121_2_1 elevenTwoOrbitOK121_2_0 elevenTwoOrbitOK121_2_1

theorem elevenTwoOrbitOK121_2 : ∀ q∈elevenTwoWires121_2, orbitChoiceValid elevenTwoShape121 elevenTwoFix121_2 13 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape121 elevenTwoFix121_2 13 q (by decide +kernel) (elevenTwoOrbitOK121_2Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
