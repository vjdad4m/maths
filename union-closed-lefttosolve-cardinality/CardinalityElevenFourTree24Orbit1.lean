import CardinalityElevenFourTree24Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourOrbitOK24_1_0 : ∀ q∈elevenFourWires24_1_0, orbitChoiceFast elevenFourShape24 elevenFourFix24_1 385 q := by decide +kernel
private theorem elevenFourOrbitOK24_1_1 : ∀ q∈elevenFourWires24_1_1, orbitChoiceFast elevenFourShape24 elevenFourFix24_1 385 q := by decide +kernel
private theorem elevenFourOrbitOK24_1_2 : ∀ q∈elevenFourWires24_1_2, orbitChoiceFast elevenFourShape24 elevenFourFix24_1 385 q := by decide +kernel
private theorem elevenFourOrbitOK24_1Suffix1 : ∀ q∈elevenFourWires24_1Suffix1, orbitChoiceFast elevenFourShape24 elevenFourFix24_1 385 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape24 elevenFourFix24_1 385 q) elevenFourWires24_1_1 elevenFourWires24_1_2 elevenFourOrbitOK24_1_1 elevenFourOrbitOK24_1_2
private theorem elevenFourOrbitOK24_1Suffix0 : ∀ q∈elevenFourWires24_1Suffix0, orbitChoiceFast elevenFourShape24 elevenFourFix24_1 385 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape24 elevenFourFix24_1 385 q) elevenFourWires24_1_0 elevenFourWires24_1Suffix1 elevenFourOrbitOK24_1_0 elevenFourOrbitOK24_1Suffix1

theorem elevenFourOrbitOK24_1 : ∀ q∈elevenFourWires24_1, orbitChoiceValid elevenFourShape24 elevenFourFix24_1 385 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourShape24 elevenFourFix24_1 385 q (by decide +kernel) (elevenFourOrbitOK24_1Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
