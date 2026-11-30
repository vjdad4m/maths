import CardinalityElevenFourTree42Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourOrbitOK42_11_0 : ∀ q∈elevenFourWires42_11_0, orbitChoiceFast elevenFourShape42 elevenFourFix42_11 1681 q := by decide +kernel
private theorem elevenFourOrbitOK42_11_1 : ∀ q∈elevenFourWires42_11_1, orbitChoiceFast elevenFourShape42 elevenFourFix42_11 1681 q := by decide +kernel
private theorem elevenFourOrbitOK42_11Suffix0 : ∀ q∈elevenFourWires42_11Suffix0, orbitChoiceFast elevenFourShape42 elevenFourFix42_11 1681 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape42 elevenFourFix42_11 1681 q) elevenFourWires42_11_0 elevenFourWires42_11_1 elevenFourOrbitOK42_11_0 elevenFourOrbitOK42_11_1

theorem elevenFourOrbitOK42_11 : ∀ q∈elevenFourWires42_11, orbitChoiceValid elevenFourShape42 elevenFourFix42_11 1681 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourShape42 elevenFourFix42_11 1681 q (by decide +kernel) (elevenFourOrbitOK42_11Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
