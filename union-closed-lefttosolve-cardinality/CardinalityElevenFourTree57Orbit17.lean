import CardinalityElevenFourTree57Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourOrbitOK57_17_0 : ∀ q∈elevenFourWires57_17_0, orbitChoiceFast elevenFourShape57 elevenFourFix57_17 297 q := by decide +kernel
private theorem elevenFourOrbitOK57_17_1 : ∀ q∈elevenFourWires57_17_1, orbitChoiceFast elevenFourShape57 elevenFourFix57_17 297 q := by decide +kernel
private theorem elevenFourOrbitOK57_17_2 : ∀ q∈elevenFourWires57_17_2, orbitChoiceFast elevenFourShape57 elevenFourFix57_17 297 q := by decide +kernel
private theorem elevenFourOrbitOK57_17Suffix1 : ∀ q∈elevenFourWires57_17Suffix1, orbitChoiceFast elevenFourShape57 elevenFourFix57_17 297 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape57 elevenFourFix57_17 297 q) elevenFourWires57_17_1 elevenFourWires57_17_2 elevenFourOrbitOK57_17_1 elevenFourOrbitOK57_17_2
private theorem elevenFourOrbitOK57_17Suffix0 : ∀ q∈elevenFourWires57_17Suffix0, orbitChoiceFast elevenFourShape57 elevenFourFix57_17 297 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape57 elevenFourFix57_17 297 q) elevenFourWires57_17_0 elevenFourWires57_17Suffix1 elevenFourOrbitOK57_17_0 elevenFourOrbitOK57_17Suffix1

theorem elevenFourOrbitOK57_17 : ∀ q∈elevenFourWires57_17, orbitChoiceValid elevenFourShape57 elevenFourFix57_17 297 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourShape57 elevenFourFix57_17 297 q (by decide +kernel) (elevenFourOrbitOK57_17Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
