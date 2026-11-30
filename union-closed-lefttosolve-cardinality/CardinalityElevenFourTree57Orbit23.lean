import CardinalityElevenFourTree57Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourOrbitOK57_23_0 : ∀ q∈elevenFourWires57_23_0, orbitChoiceFast elevenFourShape57 elevenFourFix57_23 800 q := by decide +kernel
private theorem elevenFourOrbitOK57_23_1 : ∀ q∈elevenFourWires57_23_1, orbitChoiceFast elevenFourShape57 elevenFourFix57_23 800 q := by decide +kernel
private theorem elevenFourOrbitOK57_23Suffix0 : ∀ q∈elevenFourWires57_23Suffix0, orbitChoiceFast elevenFourShape57 elevenFourFix57_23 800 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape57 elevenFourFix57_23 800 q) elevenFourWires57_23_0 elevenFourWires57_23_1 elevenFourOrbitOK57_23_0 elevenFourOrbitOK57_23_1

theorem elevenFourOrbitOK57_23 : ∀ q∈elevenFourWires57_23, orbitChoiceValid elevenFourShape57 elevenFourFix57_23 800 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourShape57 elevenFourFix57_23 800 q (by decide +kernel) (elevenFourOrbitOK57_23Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
