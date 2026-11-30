import CardinalityElevenFourTree73Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourOrbitOK73_1_0 : ∀ q∈elevenFourWires73_1_0, orbitChoiceFast elevenFourShape73 elevenFourFix73_1 784 q := by decide +kernel
private theorem elevenFourOrbitOK73_1_1 : ∀ q∈elevenFourWires73_1_1, orbitChoiceFast elevenFourShape73 elevenFourFix73_1 784 q := by decide +kernel
private theorem elevenFourOrbitOK73_1Suffix0 : ∀ q∈elevenFourWires73_1Suffix0, orbitChoiceFast elevenFourShape73 elevenFourFix73_1 784 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape73 elevenFourFix73_1 784 q) elevenFourWires73_1_0 elevenFourWires73_1_1 elevenFourOrbitOK73_1_0 elevenFourOrbitOK73_1_1

theorem elevenFourOrbitOK73_1 : ∀ q∈elevenFourWires73_1, orbitChoiceValid elevenFourShape73 elevenFourFix73_1 784 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourShape73 elevenFourFix73_1 784 q (by decide +kernel) (elevenFourOrbitOK73_1Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
