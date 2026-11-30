import CardinalityElevenFourTree42Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourOrbitOK42_29_0 : ∀ q∈elevenFourWires42_29_0, orbitChoiceFast elevenFourShape42 elevenFourFix42_29 147 q := by decide +kernel
private theorem elevenFourOrbitOK42_29_1 : ∀ q∈elevenFourWires42_29_1, orbitChoiceFast elevenFourShape42 elevenFourFix42_29 147 q := by decide +kernel
private theorem elevenFourOrbitOK42_29Suffix0 : ∀ q∈elevenFourWires42_29Suffix0, orbitChoiceFast elevenFourShape42 elevenFourFix42_29 147 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape42 elevenFourFix42_29 147 q) elevenFourWires42_29_0 elevenFourWires42_29_1 elevenFourOrbitOK42_29_0 elevenFourOrbitOK42_29_1

theorem elevenFourOrbitOK42_29 : ∀ q∈elevenFourWires42_29, orbitChoiceValid elevenFourShape42 elevenFourFix42_29 147 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourShape42 elevenFourFix42_29 147 q (by decide +kernel) (elevenFourOrbitOK42_29Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
