import CardinalityElevenFourTree42Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourOrbitOK42_1_0 : ∀ q∈elevenFourWires42_1_0, orbitChoiceFast elevenFourShape42 elevenFourFix42_1 49 q := by decide +kernel
private theorem elevenFourOrbitOK42_1_1 : ∀ q∈elevenFourWires42_1_1, orbitChoiceFast elevenFourShape42 elevenFourFix42_1 49 q := by decide +kernel
private theorem elevenFourOrbitOK42_1_2 : ∀ q∈elevenFourWires42_1_2, orbitChoiceFast elevenFourShape42 elevenFourFix42_1 49 q := by decide +kernel
private theorem elevenFourOrbitOK42_1_3 : ∀ q∈elevenFourWires42_1_3, orbitChoiceFast elevenFourShape42 elevenFourFix42_1 49 q := by decide +kernel
private theorem elevenFourOrbitOK42_1Suffix2 : ∀ q∈elevenFourWires42_1Suffix2, orbitChoiceFast elevenFourShape42 elevenFourFix42_1 49 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape42 elevenFourFix42_1 49 q) elevenFourWires42_1_2 elevenFourWires42_1_3 elevenFourOrbitOK42_1_2 elevenFourOrbitOK42_1_3
private theorem elevenFourOrbitOK42_1Suffix1 : ∀ q∈elevenFourWires42_1Suffix1, orbitChoiceFast elevenFourShape42 elevenFourFix42_1 49 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape42 elevenFourFix42_1 49 q) elevenFourWires42_1_1 elevenFourWires42_1Suffix2 elevenFourOrbitOK42_1_1 elevenFourOrbitOK42_1Suffix2
private theorem elevenFourOrbitOK42_1Suffix0 : ∀ q∈elevenFourWires42_1Suffix0, orbitChoiceFast elevenFourShape42 elevenFourFix42_1 49 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape42 elevenFourFix42_1 49 q) elevenFourWires42_1_0 elevenFourWires42_1Suffix1 elevenFourOrbitOK42_1_0 elevenFourOrbitOK42_1Suffix1

theorem elevenFourOrbitOK42_1 : ∀ q∈elevenFourWires42_1, orbitChoiceValid elevenFourShape42 elevenFourFix42_1 49 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourShape42 elevenFourFix42_1 49 q (by decide +kernel) (elevenFourOrbitOK42_1Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
