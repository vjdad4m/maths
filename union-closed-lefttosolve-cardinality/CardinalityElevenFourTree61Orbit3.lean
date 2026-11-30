import CardinalityElevenFourTree61Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourOrbitOK61_3_0 : ∀ q∈elevenFourWires61_3_0, orbitChoiceFast elevenFourShape61 elevenFourFix61_3 193 q := by decide +kernel
private theorem elevenFourOrbitOK61_3_1 : ∀ q∈elevenFourWires61_3_1, orbitChoiceFast elevenFourShape61 elevenFourFix61_3 193 q := by decide +kernel
private theorem elevenFourOrbitOK61_3_2 : ∀ q∈elevenFourWires61_3_2, orbitChoiceFast elevenFourShape61 elevenFourFix61_3 193 q := by decide +kernel
private theorem elevenFourOrbitOK61_3Suffix1 : ∀ q∈elevenFourWires61_3Suffix1, orbitChoiceFast elevenFourShape61 elevenFourFix61_3 193 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape61 elevenFourFix61_3 193 q) elevenFourWires61_3_1 elevenFourWires61_3_2 elevenFourOrbitOK61_3_1 elevenFourOrbitOK61_3_2
private theorem elevenFourOrbitOK61_3Suffix0 : ∀ q∈elevenFourWires61_3Suffix0, orbitChoiceFast elevenFourShape61 elevenFourFix61_3 193 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape61 elevenFourFix61_3 193 q) elevenFourWires61_3_0 elevenFourWires61_3Suffix1 elevenFourOrbitOK61_3_0 elevenFourOrbitOK61_3Suffix1

theorem elevenFourOrbitOK61_3 : ∀ q∈elevenFourWires61_3, orbitChoiceValid elevenFourShape61 elevenFourFix61_3 193 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourShape61 elevenFourFix61_3 193 q (by decide +kernel) (elevenFourOrbitOK61_3Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
