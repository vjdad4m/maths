import CardinalityElevenFourTree61Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourOrbitOK61_6_0 : ∀ q∈elevenFourWires61_6_0, orbitChoiceFast elevenFourShape61 elevenFourFix61_6 449 q := by decide +kernel
private theorem elevenFourOrbitOK61_6_1 : ∀ q∈elevenFourWires61_6_1, orbitChoiceFast elevenFourShape61 elevenFourFix61_6 449 q := by decide +kernel
private theorem elevenFourOrbitOK61_6_2 : ∀ q∈elevenFourWires61_6_2, orbitChoiceFast elevenFourShape61 elevenFourFix61_6 449 q := by decide +kernel
private theorem elevenFourOrbitOK61_6Suffix1 : ∀ q∈elevenFourWires61_6Suffix1, orbitChoiceFast elevenFourShape61 elevenFourFix61_6 449 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape61 elevenFourFix61_6 449 q) elevenFourWires61_6_1 elevenFourWires61_6_2 elevenFourOrbitOK61_6_1 elevenFourOrbitOK61_6_2
private theorem elevenFourOrbitOK61_6Suffix0 : ∀ q∈elevenFourWires61_6Suffix0, orbitChoiceFast elevenFourShape61 elevenFourFix61_6 449 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape61 elevenFourFix61_6 449 q) elevenFourWires61_6_0 elevenFourWires61_6Suffix1 elevenFourOrbitOK61_6_0 elevenFourOrbitOK61_6Suffix1

theorem elevenFourOrbitOK61_6 : ∀ q∈elevenFourWires61_6, orbitChoiceValid elevenFourShape61 elevenFourFix61_6 449 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourShape61 elevenFourFix61_6 449 q (by decide +kernel) (elevenFourOrbitOK61_6Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
