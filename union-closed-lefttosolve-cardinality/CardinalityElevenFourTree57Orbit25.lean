import CardinalityElevenFourTree57Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourOrbitOK57_25_0 : ∀ q∈elevenFourWires57_25_0, orbitChoiceFast elevenFourShape57 elevenFourFix57_25 290 q := by decide +kernel
private theorem elevenFourOrbitOK57_25_1 : ∀ q∈elevenFourWires57_25_1, orbitChoiceFast elevenFourShape57 elevenFourFix57_25 290 q := by decide +kernel
private theorem elevenFourOrbitOK57_25Suffix0 : ∀ q∈elevenFourWires57_25Suffix0, orbitChoiceFast elevenFourShape57 elevenFourFix57_25 290 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape57 elevenFourFix57_25 290 q) elevenFourWires57_25_0 elevenFourWires57_25_1 elevenFourOrbitOK57_25_0 elevenFourOrbitOK57_25_1

theorem elevenFourOrbitOK57_25 : ∀ q∈elevenFourWires57_25, orbitChoiceValid elevenFourShape57 elevenFourFix57_25 290 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourShape57 elevenFourFix57_25 290 q (by decide +kernel) (elevenFourOrbitOK57_25Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
