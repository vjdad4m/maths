import CardinalityElevenFourTree57Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourOrbitOK57_5_0 : ∀ q∈elevenFourWires57_5_0, orbitChoiceFast elevenFourShape57 elevenFourFix57_5 227 q := by decide +kernel
private theorem elevenFourOrbitOK57_5_1 : ∀ q∈elevenFourWires57_5_1, orbitChoiceFast elevenFourShape57 elevenFourFix57_5 227 q := by decide +kernel
private theorem elevenFourOrbitOK57_5_2 : ∀ q∈elevenFourWires57_5_2, orbitChoiceFast elevenFourShape57 elevenFourFix57_5 227 q := by decide +kernel
private theorem elevenFourOrbitOK57_5Suffix1 : ∀ q∈elevenFourWires57_5Suffix1, orbitChoiceFast elevenFourShape57 elevenFourFix57_5 227 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape57 elevenFourFix57_5 227 q) elevenFourWires57_5_1 elevenFourWires57_5_2 elevenFourOrbitOK57_5_1 elevenFourOrbitOK57_5_2
private theorem elevenFourOrbitOK57_5Suffix0 : ∀ q∈elevenFourWires57_5Suffix0, orbitChoiceFast elevenFourShape57 elevenFourFix57_5 227 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape57 elevenFourFix57_5 227 q) elevenFourWires57_5_0 elevenFourWires57_5Suffix1 elevenFourOrbitOK57_5_0 elevenFourOrbitOK57_5Suffix1

theorem elevenFourOrbitOK57_5 : ∀ q∈elevenFourWires57_5, orbitChoiceValid elevenFourShape57 elevenFourFix57_5 227 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourShape57 elevenFourFix57_5 227 q (by decide +kernel) (elevenFourOrbitOK57_5Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
