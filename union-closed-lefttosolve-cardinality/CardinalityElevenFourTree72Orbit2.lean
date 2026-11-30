import CardinalityElevenFourTree72Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourOrbitOK72_2_0 : ∀ q∈elevenFourWires72_2_0, orbitChoiceFast elevenFourShape72 elevenFourFix72_2 401 q := by decide +kernel
private theorem elevenFourOrbitOK72_2_1 : ∀ q∈elevenFourWires72_2_1, orbitChoiceFast elevenFourShape72 elevenFourFix72_2 401 q := by decide +kernel
private theorem elevenFourOrbitOK72_2Suffix0 : ∀ q∈elevenFourWires72_2Suffix0, orbitChoiceFast elevenFourShape72 elevenFourFix72_2 401 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape72 elevenFourFix72_2 401 q) elevenFourWires72_2_0 elevenFourWires72_2_1 elevenFourOrbitOK72_2_0 elevenFourOrbitOK72_2_1

theorem elevenFourOrbitOK72_2 : ∀ q∈elevenFourWires72_2, orbitChoiceValid elevenFourShape72 elevenFourFix72_2 401 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourShape72 elevenFourFix72_2 401 q (by decide +kernel) (elevenFourOrbitOK72_2Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
