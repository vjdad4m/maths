import CardinalityElevenFourTree61Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourOrbitOK61_4_0 : ∀ q∈elevenFourWires61_4_0, orbitChoiceFast elevenFourShape61 elevenFourFix61_4 73 q := by decide +kernel
private theorem elevenFourOrbitOK61_4_1 : ∀ q∈elevenFourWires61_4_1, orbitChoiceFast elevenFourShape61 elevenFourFix61_4 73 q := by decide +kernel
private theorem elevenFourOrbitOK61_4_2 : ∀ q∈elevenFourWires61_4_2, orbitChoiceFast elevenFourShape61 elevenFourFix61_4 73 q := by decide +kernel
private theorem elevenFourOrbitOK61_4Suffix1 : ∀ q∈elevenFourWires61_4Suffix1, orbitChoiceFast elevenFourShape61 elevenFourFix61_4 73 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape61 elevenFourFix61_4 73 q) elevenFourWires61_4_1 elevenFourWires61_4_2 elevenFourOrbitOK61_4_1 elevenFourOrbitOK61_4_2
private theorem elevenFourOrbitOK61_4Suffix0 : ∀ q∈elevenFourWires61_4Suffix0, orbitChoiceFast elevenFourShape61 elevenFourFix61_4 73 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape61 elevenFourFix61_4 73 q) elevenFourWires61_4_0 elevenFourWires61_4Suffix1 elevenFourOrbitOK61_4_0 elevenFourOrbitOK61_4Suffix1

theorem elevenFourOrbitOK61_4 : ∀ q∈elevenFourWires61_4, orbitChoiceValid elevenFourShape61 elevenFourFix61_4 73 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourShape61 elevenFourFix61_4 73 q (by decide +kernel) (elevenFourOrbitOK61_4Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
