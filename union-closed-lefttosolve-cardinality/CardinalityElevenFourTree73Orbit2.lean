import CardinalityElevenFourTree73Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourOrbitOK73_2_0 : ∀ q∈elevenFourWires73_2_0, orbitChoiceFast elevenFourShape73 elevenFourFix73_2 304 q := by decide +kernel
private theorem elevenFourOrbitOK73_2_1 : ∀ q∈elevenFourWires73_2_1, orbitChoiceFast elevenFourShape73 elevenFourFix73_2 304 q := by decide +kernel
private theorem elevenFourOrbitOK73_2Suffix0 : ∀ q∈elevenFourWires73_2Suffix0, orbitChoiceFast elevenFourShape73 elevenFourFix73_2 304 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape73 elevenFourFix73_2 304 q) elevenFourWires73_2_0 elevenFourWires73_2_1 elevenFourOrbitOK73_2_0 elevenFourOrbitOK73_2_1

theorem elevenFourOrbitOK73_2 : ∀ q∈elevenFourWires73_2, orbitChoiceValid elevenFourShape73 elevenFourFix73_2 304 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourShape73 elevenFourFix73_2 304 q (by decide +kernel) (elevenFourOrbitOK73_2Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
