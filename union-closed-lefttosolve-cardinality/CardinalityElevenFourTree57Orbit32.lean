import CardinalityElevenFourTree57Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourOrbitOK57_32_0 : ∀ q∈elevenFourWires57_32_0, orbitChoiceFast elevenFourShape57 elevenFourFix57_32 300 q := by decide +kernel
private theorem elevenFourOrbitOK57_32_1 : ∀ q∈elevenFourWires57_32_1, orbitChoiceFast elevenFourShape57 elevenFourFix57_32 300 q := by decide +kernel
private theorem elevenFourOrbitOK57_32Suffix0 : ∀ q∈elevenFourWires57_32Suffix0, orbitChoiceFast elevenFourShape57 elevenFourFix57_32 300 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape57 elevenFourFix57_32 300 q) elevenFourWires57_32_0 elevenFourWires57_32_1 elevenFourOrbitOK57_32_0 elevenFourOrbitOK57_32_1

theorem elevenFourOrbitOK57_32 : ∀ q∈elevenFourWires57_32, orbitChoiceValid elevenFourShape57 elevenFourFix57_32 300 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourShape57 elevenFourFix57_32 300 q (by decide +kernel) (elevenFourOrbitOK57_32Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
