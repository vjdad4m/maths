import CardinalityElevenFourTree61Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourOrbitOK61_7_0 : ∀ q∈elevenFourWires61_7_0, orbitChoiceFast elevenFourShape61 elevenFourFix61_7 448 q := by decide +kernel
private theorem elevenFourOrbitOK61_7_1 : ∀ q∈elevenFourWires61_7_1, orbitChoiceFast elevenFourShape61 elevenFourFix61_7 448 q := by decide +kernel
private theorem elevenFourOrbitOK61_7Suffix0 : ∀ q∈elevenFourWires61_7Suffix0, orbitChoiceFast elevenFourShape61 elevenFourFix61_7 448 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape61 elevenFourFix61_7 448 q) elevenFourWires61_7_0 elevenFourWires61_7_1 elevenFourOrbitOK61_7_0 elevenFourOrbitOK61_7_1

theorem elevenFourOrbitOK61_7 : ∀ q∈elevenFourWires61_7, orbitChoiceValid elevenFourShape61 elevenFourFix61_7 448 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourShape61 elevenFourFix61_7 448 q (by decide +kernel) (elevenFourOrbitOK61_7Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
