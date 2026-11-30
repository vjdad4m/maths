import CardinalityElevenFourTree24Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourOrbitOK24_3_0 : ∀ q∈elevenFourWires24_3_0, orbitChoiceFast elevenFourShape24 elevenFourFix24_3 145 q := by decide +kernel
private theorem elevenFourOrbitOK24_3_1 : ∀ q∈elevenFourWires24_3_1, orbitChoiceFast elevenFourShape24 elevenFourFix24_3 145 q := by decide +kernel
private theorem elevenFourOrbitOK24_3Suffix0 : ∀ q∈elevenFourWires24_3Suffix0, orbitChoiceFast elevenFourShape24 elevenFourFix24_3 145 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape24 elevenFourFix24_3 145 q) elevenFourWires24_3_0 elevenFourWires24_3_1 elevenFourOrbitOK24_3_0 elevenFourOrbitOK24_3_1

theorem elevenFourOrbitOK24_3 : ∀ q∈elevenFourWires24_3, orbitChoiceValid elevenFourShape24 elevenFourFix24_3 145 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourShape24 elevenFourFix24_3 145 q (by decide +kernel) (elevenFourOrbitOK24_3Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
