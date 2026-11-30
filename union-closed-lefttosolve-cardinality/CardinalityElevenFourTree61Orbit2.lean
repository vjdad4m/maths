import CardinalityElevenFourTree61Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourOrbitOK61_2_0 : ∀ q∈elevenFourWires61_2_0, orbitChoiceFast elevenFourShape61 elevenFourFix61_2 200 q := by decide +kernel
private theorem elevenFourOrbitOK61_2_1 : ∀ q∈elevenFourWires61_2_1, orbitChoiceFast elevenFourShape61 elevenFourFix61_2 200 q := by decide +kernel
private theorem elevenFourOrbitOK61_2_2 : ∀ q∈elevenFourWires61_2_2, orbitChoiceFast elevenFourShape61 elevenFourFix61_2 200 q := by decide +kernel
private theorem elevenFourOrbitOK61_2Suffix1 : ∀ q∈elevenFourWires61_2Suffix1, orbitChoiceFast elevenFourShape61 elevenFourFix61_2 200 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape61 elevenFourFix61_2 200 q) elevenFourWires61_2_1 elevenFourWires61_2_2 elevenFourOrbitOK61_2_1 elevenFourOrbitOK61_2_2
private theorem elevenFourOrbitOK61_2Suffix0 : ∀ q∈elevenFourWires61_2Suffix0, orbitChoiceFast elevenFourShape61 elevenFourFix61_2 200 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape61 elevenFourFix61_2 200 q) elevenFourWires61_2_0 elevenFourWires61_2Suffix1 elevenFourOrbitOK61_2_0 elevenFourOrbitOK61_2Suffix1

theorem elevenFourOrbitOK61_2 : ∀ q∈elevenFourWires61_2, orbitChoiceValid elevenFourShape61 elevenFourFix61_2 200 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourShape61 elevenFourFix61_2 200 q (by decide +kernel) (elevenFourOrbitOK61_2Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
