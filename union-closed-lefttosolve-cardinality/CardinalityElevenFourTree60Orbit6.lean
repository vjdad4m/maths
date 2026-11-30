import CardinalityElevenFourTree60Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourOrbitOK60_6_0 : ∀ q∈elevenFourWires60_6_0, orbitChoiceFast elevenFourShape60 elevenFourFix60_6 1609 q := by decide +kernel
private theorem elevenFourOrbitOK60_6_1 : ∀ q∈elevenFourWires60_6_1, orbitChoiceFast elevenFourShape60 elevenFourFix60_6 1609 q := by decide +kernel
private theorem elevenFourOrbitOK60_6Suffix0 : ∀ q∈elevenFourWires60_6Suffix0, orbitChoiceFast elevenFourShape60 elevenFourFix60_6 1609 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape60 elevenFourFix60_6 1609 q) elevenFourWires60_6_0 elevenFourWires60_6_1 elevenFourOrbitOK60_6_0 elevenFourOrbitOK60_6_1

theorem elevenFourOrbitOK60_6 : ∀ q∈elevenFourWires60_6, orbitChoiceValid elevenFourShape60 elevenFourFix60_6 1609 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourShape60 elevenFourFix60_6 1609 q (by decide +kernel) (elevenFourOrbitOK60_6Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
