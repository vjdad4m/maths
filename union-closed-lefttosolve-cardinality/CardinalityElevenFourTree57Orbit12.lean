import CardinalityElevenFourTree57Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourOrbitOK57_12_0 : ∀ q∈elevenFourWires57_12_0, orbitChoiceFast elevenFourShape57 elevenFourFix57_12 301 q := by decide +kernel
private theorem elevenFourOrbitOK57_12_1 : ∀ q∈elevenFourWires57_12_1, orbitChoiceFast elevenFourShape57 elevenFourFix57_12 301 q := by decide +kernel
private theorem elevenFourOrbitOK57_12_2 : ∀ q∈elevenFourWires57_12_2, orbitChoiceFast elevenFourShape57 elevenFourFix57_12 301 q := by decide +kernel
private theorem elevenFourOrbitOK57_12Suffix1 : ∀ q∈elevenFourWires57_12Suffix1, orbitChoiceFast elevenFourShape57 elevenFourFix57_12 301 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape57 elevenFourFix57_12 301 q) elevenFourWires57_12_1 elevenFourWires57_12_2 elevenFourOrbitOK57_12_1 elevenFourOrbitOK57_12_2
private theorem elevenFourOrbitOK57_12Suffix0 : ∀ q∈elevenFourWires57_12Suffix0, orbitChoiceFast elevenFourShape57 elevenFourFix57_12 301 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape57 elevenFourFix57_12 301 q) elevenFourWires57_12_0 elevenFourWires57_12Suffix1 elevenFourOrbitOK57_12_0 elevenFourOrbitOK57_12Suffix1

theorem elevenFourOrbitOK57_12 : ∀ q∈elevenFourWires57_12, orbitChoiceValid elevenFourShape57 elevenFourFix57_12 301 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourShape57 elevenFourFix57_12 301 q (by decide +kernel) (elevenFourOrbitOK57_12Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
