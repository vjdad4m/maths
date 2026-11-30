import CardinalityElevenFourTree61Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourOrbitOK61_1_0 : ∀ q∈elevenFourWires61_1_0, orbitChoiceFast elevenFourShape61 elevenFourFix61_1 201 q := by decide +kernel
private theorem elevenFourOrbitOK61_1_1 : ∀ q∈elevenFourWires61_1_1, orbitChoiceFast elevenFourShape61 elevenFourFix61_1 201 q := by decide +kernel
private theorem elevenFourOrbitOK61_1_2 : ∀ q∈elevenFourWires61_1_2, orbitChoiceFast elevenFourShape61 elevenFourFix61_1 201 q := by decide +kernel
private theorem elevenFourOrbitOK61_1_3 : ∀ q∈elevenFourWires61_1_3, orbitChoiceFast elevenFourShape61 elevenFourFix61_1 201 q := by decide +kernel
private theorem elevenFourOrbitOK61_1_4 : ∀ q∈elevenFourWires61_1_4, orbitChoiceFast elevenFourShape61 elevenFourFix61_1 201 q := by decide +kernel
private theorem elevenFourOrbitOK61_1Suffix3 : ∀ q∈elevenFourWires61_1Suffix3, orbitChoiceFast elevenFourShape61 elevenFourFix61_1 201 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape61 elevenFourFix61_1 201 q) elevenFourWires61_1_3 elevenFourWires61_1_4 elevenFourOrbitOK61_1_3 elevenFourOrbitOK61_1_4
private theorem elevenFourOrbitOK61_1Suffix2 : ∀ q∈elevenFourWires61_1Suffix2, orbitChoiceFast elevenFourShape61 elevenFourFix61_1 201 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape61 elevenFourFix61_1 201 q) elevenFourWires61_1_2 elevenFourWires61_1Suffix3 elevenFourOrbitOK61_1_2 elevenFourOrbitOK61_1Suffix3
private theorem elevenFourOrbitOK61_1Suffix1 : ∀ q∈elevenFourWires61_1Suffix1, orbitChoiceFast elevenFourShape61 elevenFourFix61_1 201 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape61 elevenFourFix61_1 201 q) elevenFourWires61_1_1 elevenFourWires61_1Suffix2 elevenFourOrbitOK61_1_1 elevenFourOrbitOK61_1Suffix2
private theorem elevenFourOrbitOK61_1Suffix0 : ∀ q∈elevenFourWires61_1Suffix0, orbitChoiceFast elevenFourShape61 elevenFourFix61_1 201 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape61 elevenFourFix61_1 201 q) elevenFourWires61_1_0 elevenFourWires61_1Suffix1 elevenFourOrbitOK61_1_0 elevenFourOrbitOK61_1Suffix1

theorem elevenFourOrbitOK61_1 : ∀ q∈elevenFourWires61_1, orbitChoiceValid elevenFourShape61 elevenFourFix61_1 201 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourShape61 elevenFourFix61_1 201 q (by decide +kernel) (elevenFourOrbitOK61_1Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
