import CardinalityElevenFourTree73Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourOrbitOK73_3_0 : ∀ q∈elevenFourWires73_3_0, orbitChoiceFast elevenFourShape73 elevenFourFix73_3 276 q := by decide +kernel
private theorem elevenFourOrbitOK73_3_1 : ∀ q∈elevenFourWires73_3_1, orbitChoiceFast elevenFourShape73 elevenFourFix73_3 276 q := by decide +kernel
private theorem elevenFourOrbitOK73_3Suffix0 : ∀ q∈elevenFourWires73_3Suffix0, orbitChoiceFast elevenFourShape73 elevenFourFix73_3 276 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape73 elevenFourFix73_3 276 q) elevenFourWires73_3_0 elevenFourWires73_3_1 elevenFourOrbitOK73_3_0 elevenFourOrbitOK73_3_1

theorem elevenFourOrbitOK73_3 : ∀ q∈elevenFourWires73_3, orbitChoiceValid elevenFourShape73 elevenFourFix73_3 276 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourShape73 elevenFourFix73_3 276 q (by decide +kernel) (elevenFourOrbitOK73_3Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
