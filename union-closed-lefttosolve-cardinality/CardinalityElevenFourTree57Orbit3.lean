import CardinalityElevenFourTree57Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourOrbitOK57_3_0 : ∀ q∈elevenFourWires57_3_0, orbitChoiceFast elevenFourShape57 elevenFourFix57_3 224 q := by decide +kernel
private theorem elevenFourOrbitOK57_3_1 : ∀ q∈elevenFourWires57_3_1, orbitChoiceFast elevenFourShape57 elevenFourFix57_3 224 q := by decide +kernel
private theorem elevenFourOrbitOK57_3_2 : ∀ q∈elevenFourWires57_3_2, orbitChoiceFast elevenFourShape57 elevenFourFix57_3 224 q := by decide +kernel
private theorem elevenFourOrbitOK57_3Suffix1 : ∀ q∈elevenFourWires57_3Suffix1, orbitChoiceFast elevenFourShape57 elevenFourFix57_3 224 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape57 elevenFourFix57_3 224 q) elevenFourWires57_3_1 elevenFourWires57_3_2 elevenFourOrbitOK57_3_1 elevenFourOrbitOK57_3_2
private theorem elevenFourOrbitOK57_3Suffix0 : ∀ q∈elevenFourWires57_3Suffix0, orbitChoiceFast elevenFourShape57 elevenFourFix57_3 224 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape57 elevenFourFix57_3 224 q) elevenFourWires57_3_0 elevenFourWires57_3Suffix1 elevenFourOrbitOK57_3_0 elevenFourOrbitOK57_3Suffix1

theorem elevenFourOrbitOK57_3 : ∀ q∈elevenFourWires57_3, orbitChoiceValid elevenFourShape57 elevenFourFix57_3 224 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourShape57 elevenFourFix57_3 224 q (by decide +kernel) (elevenFourOrbitOK57_3Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
