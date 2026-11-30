import CardinalityElevenFourTree73Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourOrbitOK73_4_0 : ∀ q∈elevenFourWires73_4_0, orbitChoiceFast elevenFourShape73 elevenFourFix73_4 273 q := by decide +kernel
private theorem elevenFourOrbitOK73_4_1 : ∀ q∈elevenFourWires73_4_1, orbitChoiceFast elevenFourShape73 elevenFourFix73_4 273 q := by decide +kernel
private theorem elevenFourOrbitOK73_4Suffix0 : ∀ q∈elevenFourWires73_4Suffix0, orbitChoiceFast elevenFourShape73 elevenFourFix73_4 273 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape73 elevenFourFix73_4 273 q) elevenFourWires73_4_0 elevenFourWires73_4_1 elevenFourOrbitOK73_4_0 elevenFourOrbitOK73_4_1

theorem elevenFourOrbitOK73_4 : ∀ q∈elevenFourWires73_4, orbitChoiceValid elevenFourShape73 elevenFourFix73_4 273 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourShape73 elevenFourFix73_4 273 q (by decide +kernel) (elevenFourOrbitOK73_4Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
