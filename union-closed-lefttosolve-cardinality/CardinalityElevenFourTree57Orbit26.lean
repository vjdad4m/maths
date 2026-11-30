import CardinalityElevenFourTree57Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourOrbitOK57_26_0 : ∀ q∈elevenFourWires57_26_0, orbitChoiceFast elevenFourShape57 elevenFourFix57_26 864 q := by decide +kernel
private theorem elevenFourOrbitOK57_26_1 : ∀ q∈elevenFourWires57_26_1, orbitChoiceFast elevenFourShape57 elevenFourFix57_26 864 q := by decide +kernel
private theorem elevenFourOrbitOK57_26Suffix0 : ∀ q∈elevenFourWires57_26Suffix0, orbitChoiceFast elevenFourShape57 elevenFourFix57_26 864 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape57 elevenFourFix57_26 864 q) elevenFourWires57_26_0 elevenFourWires57_26_1 elevenFourOrbitOK57_26_0 elevenFourOrbitOK57_26_1

theorem elevenFourOrbitOK57_26 : ∀ q∈elevenFourWires57_26, orbitChoiceValid elevenFourShape57 elevenFourFix57_26 864 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourShape57 elevenFourFix57_26 864 q (by decide +kernel) (elevenFourOrbitOK57_26Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
