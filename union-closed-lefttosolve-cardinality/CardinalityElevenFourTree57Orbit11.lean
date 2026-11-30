import CardinalityElevenFourTree57Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourOrbitOK57_11_0 : ∀ q∈elevenFourWires57_11_0, orbitChoiceFast elevenFourShape57 elevenFourFix57_11 865 q := by decide +kernel
private theorem elevenFourOrbitOK57_11_1 : ∀ q∈elevenFourWires57_11_1, orbitChoiceFast elevenFourShape57 elevenFourFix57_11 865 q := by decide +kernel
private theorem elevenFourOrbitOK57_11_2 : ∀ q∈elevenFourWires57_11_2, orbitChoiceFast elevenFourShape57 elevenFourFix57_11 865 q := by decide +kernel
private theorem elevenFourOrbitOK57_11Suffix1 : ∀ q∈elevenFourWires57_11Suffix1, orbitChoiceFast elevenFourShape57 elevenFourFix57_11 865 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape57 elevenFourFix57_11 865 q) elevenFourWires57_11_1 elevenFourWires57_11_2 elevenFourOrbitOK57_11_1 elevenFourOrbitOK57_11_2
private theorem elevenFourOrbitOK57_11Suffix0 : ∀ q∈elevenFourWires57_11Suffix0, orbitChoiceFast elevenFourShape57 elevenFourFix57_11 865 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape57 elevenFourFix57_11 865 q) elevenFourWires57_11_0 elevenFourWires57_11Suffix1 elevenFourOrbitOK57_11_0 elevenFourOrbitOK57_11Suffix1

theorem elevenFourOrbitOK57_11 : ∀ q∈elevenFourWires57_11, orbitChoiceValid elevenFourShape57 elevenFourFix57_11 865 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourShape57 elevenFourFix57_11 865 q (by decide +kernel) (elevenFourOrbitOK57_11Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
