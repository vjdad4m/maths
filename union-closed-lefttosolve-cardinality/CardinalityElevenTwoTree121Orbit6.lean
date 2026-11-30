import CardinalityElevenTwoTree121Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK121_6_0 : ∀ q∈elevenTwoWires121_6_0, orbitChoiceFast elevenTwoShape121 elevenTwoFix121_6 1564 q := by decide +kernel
private theorem elevenTwoOrbitOK121_6_1 : ∀ q∈elevenTwoWires121_6_1, orbitChoiceFast elevenTwoShape121 elevenTwoFix121_6 1564 q := by decide +kernel
private theorem elevenTwoOrbitOK121_6Suffix0 : ∀ q∈elevenTwoWires121_6Suffix0, orbitChoiceFast elevenTwoShape121 elevenTwoFix121_6 1564 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape121 elevenTwoFix121_6 1564 q) elevenTwoWires121_6_0 elevenTwoWires121_6_1 elevenTwoOrbitOK121_6_0 elevenTwoOrbitOK121_6_1

theorem elevenTwoOrbitOK121_6 : ∀ q∈elevenTwoWires121_6, orbitChoiceValid elevenTwoShape121 elevenTwoFix121_6 1564 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape121 elevenTwoFix121_6 1564 q (by decide +kernel) (elevenTwoOrbitOK121_6Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
