import CardinalityElevenFourTree60Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourOrbitOK60_2_0 : ∀ q∈elevenFourWires60_2_0, orbitChoiceFast elevenFourShape60 elevenFourFix60_2 201 q := by decide +kernel
private theorem elevenFourOrbitOK60_2_1 : ∀ q∈elevenFourWires60_2_1, orbitChoiceFast elevenFourShape60 elevenFourFix60_2 201 q := by decide +kernel
private theorem elevenFourOrbitOK60_2Suffix0 : ∀ q∈elevenFourWires60_2Suffix0, orbitChoiceFast elevenFourShape60 elevenFourFix60_2 201 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape60 elevenFourFix60_2 201 q) elevenFourWires60_2_0 elevenFourWires60_2_1 elevenFourOrbitOK60_2_0 elevenFourOrbitOK60_2_1

theorem elevenFourOrbitOK60_2 : ∀ q∈elevenFourWires60_2, orbitChoiceValid elevenFourShape60 elevenFourFix60_2 201 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourShape60 elevenFourFix60_2 201 q (by decide +kernel) (elevenFourOrbitOK60_2Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
