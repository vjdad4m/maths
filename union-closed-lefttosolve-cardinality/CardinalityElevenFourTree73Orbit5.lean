import CardinalityElevenFourTree73Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourOrbitOK73_5_0 : ∀ q∈elevenFourWires73_5_0, orbitChoiceFast elevenFourShape73 elevenFourFix73_5 816 q := by decide +kernel
private theorem elevenFourOrbitOK73_5_1 : ∀ q∈elevenFourWires73_5_1, orbitChoiceFast elevenFourShape73 elevenFourFix73_5 816 q := by decide +kernel
private theorem elevenFourOrbitOK73_5Suffix0 : ∀ q∈elevenFourWires73_5Suffix0, orbitChoiceFast elevenFourShape73 elevenFourFix73_5 816 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape73 elevenFourFix73_5 816 q) elevenFourWires73_5_0 elevenFourWires73_5_1 elevenFourOrbitOK73_5_0 elevenFourOrbitOK73_5_1

theorem elevenFourOrbitOK73_5 : ∀ q∈elevenFourWires73_5, orbitChoiceValid elevenFourShape73 elevenFourFix73_5 816 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourShape73 elevenFourFix73_5 816 q (by decide +kernel) (elevenFourOrbitOK73_5Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
