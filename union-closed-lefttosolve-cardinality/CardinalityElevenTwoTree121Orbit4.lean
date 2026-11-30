import CardinalityElevenTwoTree121Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK121_4_0 : ∀ q∈elevenTwoWires121_4_0, orbitChoiceFast elevenTwoShape121 elevenTwoFix121_4 396 q := by decide +kernel
private theorem elevenTwoOrbitOK121_4_1 : ∀ q∈elevenTwoWires121_4_1, orbitChoiceFast elevenTwoShape121 elevenTwoFix121_4 396 q := by decide +kernel
private theorem elevenTwoOrbitOK121_4Suffix0 : ∀ q∈elevenTwoWires121_4Suffix0, orbitChoiceFast elevenTwoShape121 elevenTwoFix121_4 396 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape121 elevenTwoFix121_4 396 q) elevenTwoWires121_4_0 elevenTwoWires121_4_1 elevenTwoOrbitOK121_4_0 elevenTwoOrbitOK121_4_1

theorem elevenTwoOrbitOK121_4 : ∀ q∈elevenTwoWires121_4, orbitChoiceValid elevenTwoShape121 elevenTwoFix121_4 396 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape121 elevenTwoFix121_4 396 q (by decide +kernel) (elevenTwoOrbitOK121_4Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
