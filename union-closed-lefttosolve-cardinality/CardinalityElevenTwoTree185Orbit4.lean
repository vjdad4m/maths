import CardinalityElevenTwoTree185Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK185_4_0 : ∀ q∈elevenTwoWires185_4_0, orbitChoiceFast elevenTwoShape185 elevenTwoFix185_4 1584 q := by decide +kernel
private theorem elevenTwoOrbitOK185_4_1 : ∀ q∈elevenTwoWires185_4_1, orbitChoiceFast elevenTwoShape185 elevenTwoFix185_4 1584 q := by decide +kernel
private theorem elevenTwoOrbitOK185_4Suffix0 : ∀ q∈elevenTwoWires185_4Suffix0, orbitChoiceFast elevenTwoShape185 elevenTwoFix185_4 1584 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape185 elevenTwoFix185_4 1584 q) elevenTwoWires185_4_0 elevenTwoWires185_4_1 elevenTwoOrbitOK185_4_0 elevenTwoOrbitOK185_4_1

theorem elevenTwoOrbitOK185_4 : ∀ q∈elevenTwoWires185_4, orbitChoiceValid elevenTwoShape185 elevenTwoFix185_4 1584 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape185 elevenTwoFix185_4 1584 q (by decide +kernel) (elevenTwoOrbitOK185_4Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
