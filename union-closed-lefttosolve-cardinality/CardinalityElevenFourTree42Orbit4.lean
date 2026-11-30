import CardinalityElevenFourTree42Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourOrbitOK42_4_0 : ∀ q∈elevenFourWires42_4_0, orbitChoiceFast elevenFourShape42 elevenFourFix42_4 115 q := by decide +kernel
private theorem elevenFourOrbitOK42_4_1 : ∀ q∈elevenFourWires42_4_1, orbitChoiceFast elevenFourShape42 elevenFourFix42_4 115 q := by decide +kernel
private theorem elevenFourOrbitOK42_4_2 : ∀ q∈elevenFourWires42_4_2, orbitChoiceFast elevenFourShape42 elevenFourFix42_4 115 q := by decide +kernel
private theorem elevenFourOrbitOK42_4_3 : ∀ q∈elevenFourWires42_4_3, orbitChoiceFast elevenFourShape42 elevenFourFix42_4 115 q := by decide +kernel
private theorem elevenFourOrbitOK42_4Suffix2 : ∀ q∈elevenFourWires42_4Suffix2, orbitChoiceFast elevenFourShape42 elevenFourFix42_4 115 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape42 elevenFourFix42_4 115 q) elevenFourWires42_4_2 elevenFourWires42_4_3 elevenFourOrbitOK42_4_2 elevenFourOrbitOK42_4_3
private theorem elevenFourOrbitOK42_4Suffix1 : ∀ q∈elevenFourWires42_4Suffix1, orbitChoiceFast elevenFourShape42 elevenFourFix42_4 115 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape42 elevenFourFix42_4 115 q) elevenFourWires42_4_1 elevenFourWires42_4Suffix2 elevenFourOrbitOK42_4_1 elevenFourOrbitOK42_4Suffix2
private theorem elevenFourOrbitOK42_4Suffix0 : ∀ q∈elevenFourWires42_4Suffix0, orbitChoiceFast elevenFourShape42 elevenFourFix42_4 115 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape42 elevenFourFix42_4 115 q) elevenFourWires42_4_0 elevenFourWires42_4Suffix1 elevenFourOrbitOK42_4_0 elevenFourOrbitOK42_4Suffix1

theorem elevenFourOrbitOK42_4 : ∀ q∈elevenFourWires42_4, orbitChoiceValid elevenFourShape42 elevenFourFix42_4 115 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourShape42 elevenFourFix42_4 115 q (by decide +kernel) (elevenFourOrbitOK42_4Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
