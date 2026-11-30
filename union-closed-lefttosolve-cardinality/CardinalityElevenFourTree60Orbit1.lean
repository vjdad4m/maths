import CardinalityElevenFourTree60Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourOrbitOK60_1_0 : ∀ q∈elevenFourWires60_1_0, orbitChoiceFast elevenFourShape60 elevenFourFix60_1 73 q := by decide +kernel
private theorem elevenFourOrbitOK60_1_1 : ∀ q∈elevenFourWires60_1_1, orbitChoiceFast elevenFourShape60 elevenFourFix60_1 73 q := by decide +kernel
private theorem elevenFourOrbitOK60_1Suffix0 : ∀ q∈elevenFourWires60_1Suffix0, orbitChoiceFast elevenFourShape60 elevenFourFix60_1 73 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape60 elevenFourFix60_1 73 q) elevenFourWires60_1_0 elevenFourWires60_1_1 elevenFourOrbitOK60_1_0 elevenFourOrbitOK60_1_1

theorem elevenFourOrbitOK60_1 : ∀ q∈elevenFourWires60_1, orbitChoiceValid elevenFourShape60 elevenFourFix60_1 73 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourShape60 elevenFourFix60_1 73 q (by decide +kernel) (elevenFourOrbitOK60_1Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
