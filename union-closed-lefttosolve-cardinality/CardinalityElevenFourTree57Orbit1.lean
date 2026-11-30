import CardinalityElevenFourTree57Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourOrbitOK57_1_0 : ∀ q∈elevenFourWires57_1_0, orbitChoiceFast elevenFourShape57 elevenFourFix57_1 225 q := by decide +kernel
private theorem elevenFourOrbitOK57_1_1 : ∀ q∈elevenFourWires57_1_1, orbitChoiceFast elevenFourShape57 elevenFourFix57_1 225 q := by decide +kernel
private theorem elevenFourOrbitOK57_1_2 : ∀ q∈elevenFourWires57_1_2, orbitChoiceFast elevenFourShape57 elevenFourFix57_1 225 q := by decide +kernel
private theorem elevenFourOrbitOK57_1_3 : ∀ q∈elevenFourWires57_1_3, orbitChoiceFast elevenFourShape57 elevenFourFix57_1 225 q := by decide +kernel
private theorem elevenFourOrbitOK57_1_4 : ∀ q∈elevenFourWires57_1_4, orbitChoiceFast elevenFourShape57 elevenFourFix57_1 225 q := by decide +kernel
private theorem elevenFourOrbitOK57_1Suffix3 : ∀ q∈elevenFourWires57_1Suffix3, orbitChoiceFast elevenFourShape57 elevenFourFix57_1 225 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape57 elevenFourFix57_1 225 q) elevenFourWires57_1_3 elevenFourWires57_1_4 elevenFourOrbitOK57_1_3 elevenFourOrbitOK57_1_4
private theorem elevenFourOrbitOK57_1Suffix2 : ∀ q∈elevenFourWires57_1Suffix2, orbitChoiceFast elevenFourShape57 elevenFourFix57_1 225 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape57 elevenFourFix57_1 225 q) elevenFourWires57_1_2 elevenFourWires57_1Suffix3 elevenFourOrbitOK57_1_2 elevenFourOrbitOK57_1Suffix3
private theorem elevenFourOrbitOK57_1Suffix1 : ∀ q∈elevenFourWires57_1Suffix1, orbitChoiceFast elevenFourShape57 elevenFourFix57_1 225 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape57 elevenFourFix57_1 225 q) elevenFourWires57_1_1 elevenFourWires57_1Suffix2 elevenFourOrbitOK57_1_1 elevenFourOrbitOK57_1Suffix2
private theorem elevenFourOrbitOK57_1Suffix0 : ∀ q∈elevenFourWires57_1Suffix0, orbitChoiceFast elevenFourShape57 elevenFourFix57_1 225 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape57 elevenFourFix57_1 225 q) elevenFourWires57_1_0 elevenFourWires57_1Suffix1 elevenFourOrbitOK57_1_0 elevenFourOrbitOK57_1Suffix1

theorem elevenFourOrbitOK57_1 : ∀ q∈elevenFourWires57_1, orbitChoiceValid elevenFourShape57 elevenFourFix57_1 225 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourShape57 elevenFourFix57_1 225 q (by decide +kernel) (elevenFourOrbitOK57_1Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
