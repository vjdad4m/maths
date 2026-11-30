import CardinalityElevenFourTree57Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourOrbitOK57_31_0 : ∀ q∈elevenFourWires57_31_0, orbitChoiceFast elevenFourShape57 elevenFourFix57_31 296 q := by decide +kernel
private theorem elevenFourOrbitOK57_31_1 : ∀ q∈elevenFourWires57_31_1, orbitChoiceFast elevenFourShape57 elevenFourFix57_31 296 q := by decide +kernel
private theorem elevenFourOrbitOK57_31Suffix0 : ∀ q∈elevenFourWires57_31Suffix0, orbitChoiceFast elevenFourShape57 elevenFourFix57_31 296 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape57 elevenFourFix57_31 296 q) elevenFourWires57_31_0 elevenFourWires57_31_1 elevenFourOrbitOK57_31_0 elevenFourOrbitOK57_31_1

theorem elevenFourOrbitOK57_31 : ∀ q∈elevenFourWires57_31, orbitChoiceValid elevenFourShape57 elevenFourFix57_31 296 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourShape57 elevenFourFix57_31 296 q (by decide +kernel) (elevenFourOrbitOK57_31Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
