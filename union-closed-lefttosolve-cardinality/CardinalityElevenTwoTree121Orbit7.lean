import CardinalityElevenTwoTree121Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK121_7_0 : ∀ q∈elevenTwoWires121_7_0, orbitChoiceFast elevenTwoShape121 elevenTwoFix121_7 1549 q := by decide +kernel
private theorem elevenTwoOrbitOK121_7_1 : ∀ q∈elevenTwoWires121_7_1, orbitChoiceFast elevenTwoShape121 elevenTwoFix121_7 1549 q := by decide +kernel
private theorem elevenTwoOrbitOK121_7Suffix0 : ∀ q∈elevenTwoWires121_7Suffix0, orbitChoiceFast elevenTwoShape121 elevenTwoFix121_7 1549 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape121 elevenTwoFix121_7 1549 q) elevenTwoWires121_7_0 elevenTwoWires121_7_1 elevenTwoOrbitOK121_7_0 elevenTwoOrbitOK121_7_1

theorem elevenTwoOrbitOK121_7 : ∀ q∈elevenTwoWires121_7, orbitChoiceValid elevenTwoShape121 elevenTwoFix121_7 1549 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape121 elevenTwoFix121_7 1549 q (by decide +kernel) (elevenTwoOrbitOK121_7Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
