import CardinalityElevenFourTree72Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourOrbitOK72_1_0 : ∀ q∈elevenFourWires72_1_0, orbitChoiceFast elevenFourShape72 elevenFourFix72_1 400 q := by decide +kernel
private theorem elevenFourOrbitOK72_1_1 : ∀ q∈elevenFourWires72_1_1, orbitChoiceFast elevenFourShape72 elevenFourFix72_1 400 q := by decide +kernel
private theorem elevenFourOrbitOK72_1Suffix0 : ∀ q∈elevenFourWires72_1Suffix0, orbitChoiceFast elevenFourShape72 elevenFourFix72_1 400 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape72 elevenFourFix72_1 400 q) elevenFourWires72_1_0 elevenFourWires72_1_1 elevenFourOrbitOK72_1_0 elevenFourOrbitOK72_1_1

theorem elevenFourOrbitOK72_1 : ∀ q∈elevenFourWires72_1, orbitChoiceValid elevenFourShape72 elevenFourFix72_1 400 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourShape72 elevenFourFix72_1 400 q (by decide +kernel) (elevenFourOrbitOK72_1Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
