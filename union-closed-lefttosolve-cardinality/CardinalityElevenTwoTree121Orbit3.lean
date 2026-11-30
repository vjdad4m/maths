import CardinalityElevenTwoTree121Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK121_3_0 : ∀ q∈elevenTwoWires121_3_0, orbitChoiceFast elevenTwoShape121 elevenTwoFix121_3 1548 q := by decide +kernel
private theorem elevenTwoOrbitOK121_3_1 : ∀ q∈elevenTwoWires121_3_1, orbitChoiceFast elevenTwoShape121 elevenTwoFix121_3 1548 q := by decide +kernel
private theorem elevenTwoOrbitOK121_3Suffix0 : ∀ q∈elevenTwoWires121_3Suffix0, orbitChoiceFast elevenTwoShape121 elevenTwoFix121_3 1548 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape121 elevenTwoFix121_3 1548 q) elevenTwoWires121_3_0 elevenTwoWires121_3_1 elevenTwoOrbitOK121_3_0 elevenTwoOrbitOK121_3_1

theorem elevenTwoOrbitOK121_3 : ∀ q∈elevenTwoWires121_3, orbitChoiceValid elevenTwoShape121 elevenTwoFix121_3 1548 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape121 elevenTwoFix121_3 1548 q (by decide +kernel) (elevenTwoOrbitOK121_3Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
