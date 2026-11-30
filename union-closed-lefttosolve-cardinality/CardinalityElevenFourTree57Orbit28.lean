import CardinalityElevenFourTree57Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourOrbitOK57_28_0 : ∀ q∈elevenFourWires57_28_0, orbitChoiceFast elevenFourShape57 elevenFourFix57_28 289 q := by decide +kernel
private theorem elevenFourOrbitOK57_28_1 : ∀ q∈elevenFourWires57_28_1, orbitChoiceFast elevenFourShape57 elevenFourFix57_28 289 q := by decide +kernel
private theorem elevenFourOrbitOK57_28Suffix0 : ∀ q∈elevenFourWires57_28Suffix0, orbitChoiceFast elevenFourShape57 elevenFourFix57_28 289 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape57 elevenFourFix57_28 289 q) elevenFourWires57_28_0 elevenFourWires57_28_1 elevenFourOrbitOK57_28_0 elevenFourOrbitOK57_28_1

theorem elevenFourOrbitOK57_28 : ∀ q∈elevenFourWires57_28, orbitChoiceValid elevenFourShape57 elevenFourFix57_28 289 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourShape57 elevenFourFix57_28 289 q (by decide +kernel) (elevenFourOrbitOK57_28Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
