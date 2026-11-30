import CardinalityElevenTwoTree121Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK121_5_0 : ∀ q∈elevenTwoWires121_5_0, orbitChoiceFast elevenTwoShape121 elevenTwoFix121_5 29 q := by decide +kernel
private theorem elevenTwoOrbitOK121_5_1 : ∀ q∈elevenTwoWires121_5_1, orbitChoiceFast elevenTwoShape121 elevenTwoFix121_5 29 q := by decide +kernel
private theorem elevenTwoOrbitOK121_5Suffix0 : ∀ q∈elevenTwoWires121_5Suffix0, orbitChoiceFast elevenTwoShape121 elevenTwoFix121_5 29 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape121 elevenTwoFix121_5 29 q) elevenTwoWires121_5_0 elevenTwoWires121_5_1 elevenTwoOrbitOK121_5_0 elevenTwoOrbitOK121_5_1

theorem elevenTwoOrbitOK121_5 : ∀ q∈elevenTwoWires121_5, orbitChoiceValid elevenTwoShape121 elevenTwoFix121_5 29 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape121 elevenTwoFix121_5 29 q (by decide +kernel) (elevenTwoOrbitOK121_5Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
