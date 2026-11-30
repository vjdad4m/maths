import CardinalityElevenFourTree57Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourOrbitOK57_2_0 : ∀ q∈elevenFourWires57_2_0, orbitChoiceFast elevenFourShape57 elevenFourFix57_2 97 q := by decide +kernel
private theorem elevenFourOrbitOK57_2_1 : ∀ q∈elevenFourWires57_2_1, orbitChoiceFast elevenFourShape57 elevenFourFix57_2 97 q := by decide +kernel
private theorem elevenFourOrbitOK57_2_2 : ∀ q∈elevenFourWires57_2_2, orbitChoiceFast elevenFourShape57 elevenFourFix57_2 97 q := by decide +kernel
private theorem elevenFourOrbitOK57_2_3 : ∀ q∈elevenFourWires57_2_3, orbitChoiceFast elevenFourShape57 elevenFourFix57_2 97 q := by decide +kernel
private theorem elevenFourOrbitOK57_2Suffix2 : ∀ q∈elevenFourWires57_2Suffix2, orbitChoiceFast elevenFourShape57 elevenFourFix57_2 97 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape57 elevenFourFix57_2 97 q) elevenFourWires57_2_2 elevenFourWires57_2_3 elevenFourOrbitOK57_2_2 elevenFourOrbitOK57_2_3
private theorem elevenFourOrbitOK57_2Suffix1 : ∀ q∈elevenFourWires57_2Suffix1, orbitChoiceFast elevenFourShape57 elevenFourFix57_2 97 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape57 elevenFourFix57_2 97 q) elevenFourWires57_2_1 elevenFourWires57_2Suffix2 elevenFourOrbitOK57_2_1 elevenFourOrbitOK57_2Suffix2
private theorem elevenFourOrbitOK57_2Suffix0 : ∀ q∈elevenFourWires57_2Suffix0, orbitChoiceFast elevenFourShape57 elevenFourFix57_2 97 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape57 elevenFourFix57_2 97 q) elevenFourWires57_2_0 elevenFourWires57_2Suffix1 elevenFourOrbitOK57_2_0 elevenFourOrbitOK57_2Suffix1

theorem elevenFourOrbitOK57_2 : ∀ q∈elevenFourWires57_2, orbitChoiceValid elevenFourShape57 elevenFourFix57_2 97 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourShape57 elevenFourFix57_2 97 q (by decide +kernel) (elevenFourOrbitOK57_2Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
