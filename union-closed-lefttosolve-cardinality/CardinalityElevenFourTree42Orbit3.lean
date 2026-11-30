import CardinalityElevenFourTree42Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourOrbitOK42_3_0 : ∀ q∈elevenFourWires42_3_0, orbitChoiceFast elevenFourShape42 elevenFourFix42_3 51 q := by decide +kernel
private theorem elevenFourOrbitOK42_3_1 : ∀ q∈elevenFourWires42_3_1, orbitChoiceFast elevenFourShape42 elevenFourFix42_3 51 q := by decide +kernel
private theorem elevenFourOrbitOK42_3_2 : ∀ q∈elevenFourWires42_3_2, orbitChoiceFast elevenFourShape42 elevenFourFix42_3 51 q := by decide +kernel
private theorem elevenFourOrbitOK42_3_3 : ∀ q∈elevenFourWires42_3_3, orbitChoiceFast elevenFourShape42 elevenFourFix42_3 51 q := by decide +kernel
private theorem elevenFourOrbitOK42_3Suffix2 : ∀ q∈elevenFourWires42_3Suffix2, orbitChoiceFast elevenFourShape42 elevenFourFix42_3 51 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape42 elevenFourFix42_3 51 q) elevenFourWires42_3_2 elevenFourWires42_3_3 elevenFourOrbitOK42_3_2 elevenFourOrbitOK42_3_3
private theorem elevenFourOrbitOK42_3Suffix1 : ∀ q∈elevenFourWires42_3Suffix1, orbitChoiceFast elevenFourShape42 elevenFourFix42_3 51 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape42 elevenFourFix42_3 51 q) elevenFourWires42_3_1 elevenFourWires42_3Suffix2 elevenFourOrbitOK42_3_1 elevenFourOrbitOK42_3Suffix2
private theorem elevenFourOrbitOK42_3Suffix0 : ∀ q∈elevenFourWires42_3Suffix0, orbitChoiceFast elevenFourShape42 elevenFourFix42_3 51 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape42 elevenFourFix42_3 51 q) elevenFourWires42_3_0 elevenFourWires42_3Suffix1 elevenFourOrbitOK42_3_0 elevenFourOrbitOK42_3Suffix1

theorem elevenFourOrbitOK42_3 : ∀ q∈elevenFourWires42_3, orbitChoiceValid elevenFourShape42 elevenFourFix42_3 51 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourShape42 elevenFourFix42_3 51 q (by decide +kernel) (elevenFourOrbitOK42_3Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
