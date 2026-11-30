import CardinalityElevenTwoTree185Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK185_2_0 : ∀ q∈elevenTwoWires185_2_0, orbitChoiceFast elevenTwoShape185 elevenTwoFix185_2 114 q := by decide +kernel
private theorem elevenTwoOrbitOK185_2_1 : ∀ q∈elevenTwoWires185_2_1, orbitChoiceFast elevenTwoShape185 elevenTwoFix185_2 114 q := by decide +kernel
private theorem elevenTwoOrbitOK185_2_2 : ∀ q∈elevenTwoWires185_2_2, orbitChoiceFast elevenTwoShape185 elevenTwoFix185_2 114 q := by decide +kernel
private theorem elevenTwoOrbitOK185_2Suffix1 : ∀ q∈elevenTwoWires185_2Suffix1, orbitChoiceFast elevenTwoShape185 elevenTwoFix185_2 114 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape185 elevenTwoFix185_2 114 q) elevenTwoWires185_2_1 elevenTwoWires185_2_2 elevenTwoOrbitOK185_2_1 elevenTwoOrbitOK185_2_2
private theorem elevenTwoOrbitOK185_2Suffix0 : ∀ q∈elevenTwoWires185_2Suffix0, orbitChoiceFast elevenTwoShape185 elevenTwoFix185_2 114 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape185 elevenTwoFix185_2 114 q) elevenTwoWires185_2_0 elevenTwoWires185_2Suffix1 elevenTwoOrbitOK185_2_0 elevenTwoOrbitOK185_2Suffix1

theorem elevenTwoOrbitOK185_2 : ∀ q∈elevenTwoWires185_2, orbitChoiceValid elevenTwoShape185 elevenTwoFix185_2 114 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape185 elevenTwoFix185_2 114 q (by decide +kernel) (elevenTwoOrbitOK185_2Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
