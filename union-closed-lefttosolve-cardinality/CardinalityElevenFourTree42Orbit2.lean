import CardinalityElevenFourTree42Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourOrbitOK42_2_0 : ∀ q∈elevenFourWires42_2_0, orbitChoiceFast elevenFourShape42 elevenFourFix42_2 113 q := by decide +kernel
private theorem elevenFourOrbitOK42_2_1 : ∀ q∈elevenFourWires42_2_1, orbitChoiceFast elevenFourShape42 elevenFourFix42_2 113 q := by decide +kernel
private theorem elevenFourOrbitOK42_2_2 : ∀ q∈elevenFourWires42_2_2, orbitChoiceFast elevenFourShape42 elevenFourFix42_2 113 q := by decide +kernel
private theorem elevenFourOrbitOK42_2_3 : ∀ q∈elevenFourWires42_2_3, orbitChoiceFast elevenFourShape42 elevenFourFix42_2 113 q := by decide +kernel
private theorem elevenFourOrbitOK42_2Suffix2 : ∀ q∈elevenFourWires42_2Suffix2, orbitChoiceFast elevenFourShape42 elevenFourFix42_2 113 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape42 elevenFourFix42_2 113 q) elevenFourWires42_2_2 elevenFourWires42_2_3 elevenFourOrbitOK42_2_2 elevenFourOrbitOK42_2_3
private theorem elevenFourOrbitOK42_2Suffix1 : ∀ q∈elevenFourWires42_2Suffix1, orbitChoiceFast elevenFourShape42 elevenFourFix42_2 113 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape42 elevenFourFix42_2 113 q) elevenFourWires42_2_1 elevenFourWires42_2Suffix2 elevenFourOrbitOK42_2_1 elevenFourOrbitOK42_2Suffix2
private theorem elevenFourOrbitOK42_2Suffix0 : ∀ q∈elevenFourWires42_2Suffix0, orbitChoiceFast elevenFourShape42 elevenFourFix42_2 113 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape42 elevenFourFix42_2 113 q) elevenFourWires42_2_0 elevenFourWires42_2Suffix1 elevenFourOrbitOK42_2_0 elevenFourOrbitOK42_2Suffix1

theorem elevenFourOrbitOK42_2 : ∀ q∈elevenFourWires42_2, orbitChoiceValid elevenFourShape42 elevenFourFix42_2 113 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourShape42 elevenFourFix42_2 113 q (by decide +kernel) (elevenFourOrbitOK42_2Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
