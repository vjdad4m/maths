import CardinalityElevenFourTree57Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourOrbitOK57_6_0 : ∀ q∈elevenFourWires57_6_0, orbitChoiceFast elevenFourShape57 elevenFourFix57_6 481 q := by decide +kernel
private theorem elevenFourOrbitOK57_6_1 : ∀ q∈elevenFourWires57_6_1, orbitChoiceFast elevenFourShape57 elevenFourFix57_6 481 q := by decide +kernel
private theorem elevenFourOrbitOK57_6_2 : ∀ q∈elevenFourWires57_6_2, orbitChoiceFast elevenFourShape57 elevenFourFix57_6 481 q := by decide +kernel
private theorem elevenFourOrbitOK57_6_3 : ∀ q∈elevenFourWires57_6_3, orbitChoiceFast elevenFourShape57 elevenFourFix57_6 481 q := by decide +kernel
private theorem elevenFourOrbitOK57_6Suffix2 : ∀ q∈elevenFourWires57_6Suffix2, orbitChoiceFast elevenFourShape57 elevenFourFix57_6 481 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape57 elevenFourFix57_6 481 q) elevenFourWires57_6_2 elevenFourWires57_6_3 elevenFourOrbitOK57_6_2 elevenFourOrbitOK57_6_3
private theorem elevenFourOrbitOK57_6Suffix1 : ∀ q∈elevenFourWires57_6Suffix1, orbitChoiceFast elevenFourShape57 elevenFourFix57_6 481 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape57 elevenFourFix57_6 481 q) elevenFourWires57_6_1 elevenFourWires57_6Suffix2 elevenFourOrbitOK57_6_1 elevenFourOrbitOK57_6Suffix2
private theorem elevenFourOrbitOK57_6Suffix0 : ∀ q∈elevenFourWires57_6Suffix0, orbitChoiceFast elevenFourShape57 elevenFourFix57_6 481 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape57 elevenFourFix57_6 481 q) elevenFourWires57_6_0 elevenFourWires57_6Suffix1 elevenFourOrbitOK57_6_0 elevenFourOrbitOK57_6Suffix1

theorem elevenFourOrbitOK57_6 : ∀ q∈elevenFourWires57_6, orbitChoiceValid elevenFourShape57 elevenFourFix57_6 481 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourShape57 elevenFourFix57_6 481 q (by decide +kernel) (elevenFourOrbitOK57_6Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
