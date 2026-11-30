import CardinalityElevenFourTree57Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourOrbitOK57_27_0 : ∀ q∈elevenFourWires57_27_0, orbitChoiceFast elevenFourShape57 elevenFourFix57_27 802 q := by decide +kernel
private theorem elevenFourOrbitOK57_27_1 : ∀ q∈elevenFourWires57_27_1, orbitChoiceFast elevenFourShape57 elevenFourFix57_27 802 q := by decide +kernel
private theorem elevenFourOrbitOK57_27Suffix0 : ∀ q∈elevenFourWires57_27Suffix0, orbitChoiceFast elevenFourShape57 elevenFourFix57_27 802 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape57 elevenFourFix57_27 802 q) elevenFourWires57_27_0 elevenFourWires57_27_1 elevenFourOrbitOK57_27_0 elevenFourOrbitOK57_27_1

theorem elevenFourOrbitOK57_27 : ∀ q∈elevenFourWires57_27, orbitChoiceValid elevenFourShape57 elevenFourFix57_27 802 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourShape57 elevenFourFix57_27 802 q (by decide +kernel) (elevenFourOrbitOK57_27Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
