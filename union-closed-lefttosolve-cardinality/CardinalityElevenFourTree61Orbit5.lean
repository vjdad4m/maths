import CardinalityElevenFourTree61Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourOrbitOK61_5_0 : ∀ q∈elevenFourWires61_5_0, orbitChoiceFast elevenFourShape61 elevenFourFix61_5 456 q := by decide +kernel
private theorem elevenFourOrbitOK61_5_1 : ∀ q∈elevenFourWires61_5_1, orbitChoiceFast elevenFourShape61 elevenFourFix61_5 456 q := by decide +kernel
private theorem elevenFourOrbitOK61_5_2 : ∀ q∈elevenFourWires61_5_2, orbitChoiceFast elevenFourShape61 elevenFourFix61_5 456 q := by decide +kernel
private theorem elevenFourOrbitOK61_5Suffix1 : ∀ q∈elevenFourWires61_5Suffix1, orbitChoiceFast elevenFourShape61 elevenFourFix61_5 456 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape61 elevenFourFix61_5 456 q) elevenFourWires61_5_1 elevenFourWires61_5_2 elevenFourOrbitOK61_5_1 elevenFourOrbitOK61_5_2
private theorem elevenFourOrbitOK61_5Suffix0 : ∀ q∈elevenFourWires61_5Suffix0, orbitChoiceFast elevenFourShape61 elevenFourFix61_5 456 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape61 elevenFourFix61_5 456 q) elevenFourWires61_5_0 elevenFourWires61_5Suffix1 elevenFourOrbitOK61_5_0 elevenFourOrbitOK61_5Suffix1

theorem elevenFourOrbitOK61_5 : ∀ q∈elevenFourWires61_5, orbitChoiceValid elevenFourShape61 elevenFourFix61_5 456 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourShape61 elevenFourFix61_5 456 q (by decide +kernel) (elevenFourOrbitOK61_5Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
