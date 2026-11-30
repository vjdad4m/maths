import CardinalityElevenFourTree42Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourOrbitOK42_42_0 : ∀ q∈elevenFourWires42_42_0, orbitChoiceFast elevenFourShape42 elevenFourFix42_42 210 q := by decide +kernel
private theorem elevenFourOrbitOK42_42_1 : ∀ q∈elevenFourWires42_42_1, orbitChoiceFast elevenFourShape42 elevenFourFix42_42 210 q := by decide +kernel
private theorem elevenFourOrbitOK42_42Suffix0 : ∀ q∈elevenFourWires42_42Suffix0, orbitChoiceFast elevenFourShape42 elevenFourFix42_42 210 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape42 elevenFourFix42_42 210 q) elevenFourWires42_42_0 elevenFourWires42_42_1 elevenFourOrbitOK42_42_0 elevenFourOrbitOK42_42_1

theorem elevenFourOrbitOK42_42 : ∀ q∈elevenFourWires42_42, orbitChoiceValid elevenFourShape42 elevenFourFix42_42 210 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourShape42 elevenFourFix42_42 210 q (by decide +kernel) (elevenFourOrbitOK42_42Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
