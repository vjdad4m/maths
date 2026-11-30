import CardinalityElevenFourTree57Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourOrbitOK57_4_0 : ∀ q∈elevenFourWires57_4_0, orbitChoiceFast elevenFourShape57 elevenFourFix57_4 104 q := by decide +kernel
private theorem elevenFourOrbitOK57_4_1 : ∀ q∈elevenFourWires57_4_1, orbitChoiceFast elevenFourShape57 elevenFourFix57_4 104 q := by decide +kernel
private theorem elevenFourOrbitOK57_4Suffix0 : ∀ q∈elevenFourWires57_4Suffix0, orbitChoiceFast elevenFourShape57 elevenFourFix57_4 104 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape57 elevenFourFix57_4 104 q) elevenFourWires57_4_0 elevenFourWires57_4_1 elevenFourOrbitOK57_4_0 elevenFourOrbitOK57_4_1

theorem elevenFourOrbitOK57_4 : ∀ q∈elevenFourWires57_4, orbitChoiceValid elevenFourShape57 elevenFourFix57_4 104 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourShape57 elevenFourFix57_4 104 q (by decide +kernel) (elevenFourOrbitOK57_4Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
