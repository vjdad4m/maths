import CardinalityElevenFourTree57Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourOrbitOK57_7_0 : ∀ q∈elevenFourWires57_7_0, orbitChoiceFast elevenFourShape57 elevenFourFix57_7 480 q := by decide +kernel
private theorem elevenFourOrbitOK57_7_1 : ∀ q∈elevenFourWires57_7_1, orbitChoiceFast elevenFourShape57 elevenFourFix57_7 480 q := by decide +kernel
private theorem elevenFourOrbitOK57_7Suffix0 : ∀ q∈elevenFourWires57_7Suffix0, orbitChoiceFast elevenFourShape57 elevenFourFix57_7 480 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape57 elevenFourFix57_7 480 q) elevenFourWires57_7_0 elevenFourWires57_7_1 elevenFourOrbitOK57_7_0 elevenFourOrbitOK57_7_1

theorem elevenFourOrbitOK57_7 : ∀ q∈elevenFourWires57_7, orbitChoiceValid elevenFourShape57 elevenFourFix57_7 480 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourShape57 elevenFourFix57_7 480 q (by decide +kernel) (elevenFourOrbitOK57_7Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
