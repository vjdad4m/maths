import CardinalityElevenFourTree57Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourOrbitOK57_20_0 : ∀ q∈elevenFourWires57_20_0, orbitChoiceFast elevenFourShape57 elevenFourFix57_20 416 q := by decide +kernel
private theorem elevenFourOrbitOK57_20_1 : ∀ q∈elevenFourWires57_20_1, orbitChoiceFast elevenFourShape57 elevenFourFix57_20 416 q := by decide +kernel
private theorem elevenFourOrbitOK57_20Suffix0 : ∀ q∈elevenFourWires57_20Suffix0, orbitChoiceFast elevenFourShape57 elevenFourFix57_20 416 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape57 elevenFourFix57_20 416 q) elevenFourWires57_20_0 elevenFourWires57_20_1 elevenFourOrbitOK57_20_0 elevenFourOrbitOK57_20_1

theorem elevenFourOrbitOK57_20 : ∀ q∈elevenFourWires57_20, orbitChoiceValid elevenFourShape57 elevenFourFix57_20 416 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourShape57 elevenFourFix57_20 416 q (by decide +kernel) (elevenFourOrbitOK57_20Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
