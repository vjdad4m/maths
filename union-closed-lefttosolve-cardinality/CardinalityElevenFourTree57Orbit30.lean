import CardinalityElevenFourTree57Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourOrbitOK57_30_0 : ∀ q∈elevenFourWires57_30_0, orbitChoiceFast elevenFourShape57 elevenFourFix57_30 354 q := by decide +kernel
private theorem elevenFourOrbitOK57_30_1 : ∀ q∈elevenFourWires57_30_1, orbitChoiceFast elevenFourShape57 elevenFourFix57_30 354 q := by decide +kernel
private theorem elevenFourOrbitOK57_30Suffix0 : ∀ q∈elevenFourWires57_30Suffix0, orbitChoiceFast elevenFourShape57 elevenFourFix57_30 354 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape57 elevenFourFix57_30 354 q) elevenFourWires57_30_0 elevenFourWires57_30_1 elevenFourOrbitOK57_30_0 elevenFourOrbitOK57_30_1

theorem elevenFourOrbitOK57_30 : ∀ q∈elevenFourWires57_30, orbitChoiceValid elevenFourShape57 elevenFourFix57_30 354 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourShape57 elevenFourFix57_30 354 q (by decide +kernel) (elevenFourOrbitOK57_30Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
