import CardinalityElevenTwoTree185Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK185_1_0 : ∀ q∈elevenTwoWires185_1_0, orbitChoiceFast elevenTwoShape185 elevenTwoFix185_1 50 q := by decide +kernel
private theorem elevenTwoOrbitOK185_1_1 : ∀ q∈elevenTwoWires185_1_1, orbitChoiceFast elevenTwoShape185 elevenTwoFix185_1 50 q := by decide +kernel
private theorem elevenTwoOrbitOK185_1_2 : ∀ q∈elevenTwoWires185_1_2, orbitChoiceFast elevenTwoShape185 elevenTwoFix185_1 50 q := by decide +kernel
private theorem elevenTwoOrbitOK185_1Suffix1 : ∀ q∈elevenTwoWires185_1Suffix1, orbitChoiceFast elevenTwoShape185 elevenTwoFix185_1 50 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape185 elevenTwoFix185_1 50 q) elevenTwoWires185_1_1 elevenTwoWires185_1_2 elevenTwoOrbitOK185_1_1 elevenTwoOrbitOK185_1_2
private theorem elevenTwoOrbitOK185_1Suffix0 : ∀ q∈elevenTwoWires185_1Suffix0, orbitChoiceFast elevenTwoShape185 elevenTwoFix185_1 50 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape185 elevenTwoFix185_1 50 q) elevenTwoWires185_1_0 elevenTwoWires185_1Suffix1 elevenTwoOrbitOK185_1_0 elevenTwoOrbitOK185_1Suffix1

theorem elevenTwoOrbitOK185_1 : ∀ q∈elevenTwoWires185_1, orbitChoiceValid elevenTwoShape185 elevenTwoFix185_1 50 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape185 elevenTwoFix185_1 50 q (by decide +kernel) (elevenTwoOrbitOK185_1Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
