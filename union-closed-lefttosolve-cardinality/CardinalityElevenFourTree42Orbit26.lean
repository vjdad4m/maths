import CardinalityElevenFourTree42Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourOrbitOK42_26_0 : ∀ q∈elevenFourWires42_26_0, orbitChoiceFast elevenFourShape42 elevenFourFix42_26 178 q := by decide +kernel
private theorem elevenFourOrbitOK42_26_1 : ∀ q∈elevenFourWires42_26_1, orbitChoiceFast elevenFourShape42 elevenFourFix42_26 178 q := by decide +kernel
private theorem elevenFourOrbitOK42_26Suffix0 : ∀ q∈elevenFourWires42_26Suffix0, orbitChoiceFast elevenFourShape42 elevenFourFix42_26 178 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape42 elevenFourFix42_26 178 q) elevenFourWires42_26_0 elevenFourWires42_26_1 elevenFourOrbitOK42_26_0 elevenFourOrbitOK42_26_1

theorem elevenFourOrbitOK42_26 : ∀ q∈elevenFourWires42_26, orbitChoiceValid elevenFourShape42 elevenFourFix42_26 178 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourShape42 elevenFourFix42_26 178 q (by decide +kernel) (elevenFourOrbitOK42_26Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
