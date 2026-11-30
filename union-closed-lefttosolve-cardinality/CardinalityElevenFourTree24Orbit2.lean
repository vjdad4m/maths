import CardinalityElevenFourTree24Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourOrbitOK24_2_0 : ∀ q∈elevenFourWires24_2_0, orbitChoiceFast elevenFourShape24 elevenFourFix24_2 387 q := by decide +kernel
private theorem elevenFourOrbitOK24_2_1 : ∀ q∈elevenFourWires24_2_1, orbitChoiceFast elevenFourShape24 elevenFourFix24_2 387 q := by decide +kernel
private theorem elevenFourOrbitOK24_2_2 : ∀ q∈elevenFourWires24_2_2, orbitChoiceFast elevenFourShape24 elevenFourFix24_2 387 q := by decide +kernel
private theorem elevenFourOrbitOK24_2Suffix1 : ∀ q∈elevenFourWires24_2Suffix1, orbitChoiceFast elevenFourShape24 elevenFourFix24_2 387 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape24 elevenFourFix24_2 387 q) elevenFourWires24_2_1 elevenFourWires24_2_2 elevenFourOrbitOK24_2_1 elevenFourOrbitOK24_2_2
private theorem elevenFourOrbitOK24_2Suffix0 : ∀ q∈elevenFourWires24_2Suffix0, orbitChoiceFast elevenFourShape24 elevenFourFix24_2 387 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape24 elevenFourFix24_2 387 q) elevenFourWires24_2_0 elevenFourWires24_2Suffix1 elevenFourOrbitOK24_2_0 elevenFourOrbitOK24_2Suffix1

theorem elevenFourOrbitOK24_2 : ∀ q∈elevenFourWires24_2, orbitChoiceValid elevenFourShape24 elevenFourFix24_2 387 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourShape24 elevenFourFix24_2 387 q (by decide +kernel) (elevenFourOrbitOK24_2Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
