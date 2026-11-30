import CardinalityElevenTwoTree185Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK185_3_0 : ∀ q∈elevenTwoWires185_3_0, orbitChoiceFast elevenTwoShape185 elevenTwoFix185_3 112 q := by decide +kernel
private theorem elevenTwoOrbitOK185_3_1 : ∀ q∈elevenTwoWires185_3_1, orbitChoiceFast elevenTwoShape185 elevenTwoFix185_3 112 q := by decide +kernel
private theorem elevenTwoOrbitOK185_3Suffix0 : ∀ q∈elevenTwoWires185_3Suffix0, orbitChoiceFast elevenTwoShape185 elevenTwoFix185_3 112 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape185 elevenTwoFix185_3 112 q) elevenTwoWires185_3_0 elevenTwoWires185_3_1 elevenTwoOrbitOK185_3_0 elevenTwoOrbitOK185_3_1

theorem elevenTwoOrbitOK185_3 : ∀ q∈elevenTwoWires185_3, orbitChoiceValid elevenTwoShape185 elevenTwoFix185_3 112 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape185 elevenTwoFix185_3 112 q (by decide +kernel) (elevenTwoOrbitOK185_3Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
