import CardinalityElevenFourTree42Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourOrbitOK42_19_0 : ∀ q∈elevenFourWires42_19_0, orbitChoiceFast elevenFourShape42 elevenFourFix42_19 85 q := by decide +kernel
private theorem elevenFourOrbitOK42_19_1 : ∀ q∈elevenFourWires42_19_1, orbitChoiceFast elevenFourShape42 elevenFourFix42_19 85 q := by decide +kernel
private theorem elevenFourOrbitOK42_19Suffix0 : ∀ q∈elevenFourWires42_19Suffix0, orbitChoiceFast elevenFourShape42 elevenFourFix42_19 85 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape42 elevenFourFix42_19 85 q) elevenFourWires42_19_0 elevenFourWires42_19_1 elevenFourOrbitOK42_19_0 elevenFourOrbitOK42_19_1

theorem elevenFourOrbitOK42_19 : ∀ q∈elevenFourWires42_19, orbitChoiceValid elevenFourShape42 elevenFourFix42_19 85 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourShape42 elevenFourFix42_19 85 q (by decide +kernel) (elevenFourOrbitOK42_19Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
