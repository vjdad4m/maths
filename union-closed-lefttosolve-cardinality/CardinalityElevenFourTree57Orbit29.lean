import CardinalityElevenFourTree57Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourOrbitOK57_29_0 : ∀ q∈elevenFourWires57_29_0, orbitChoiceFast elevenFourShape57 elevenFourFix57_29 801 q := by decide +kernel
private theorem elevenFourOrbitOK57_29_1 : ∀ q∈elevenFourWires57_29_1, orbitChoiceFast elevenFourShape57 elevenFourFix57_29 801 q := by decide +kernel
private theorem elevenFourOrbitOK57_29Suffix0 : ∀ q∈elevenFourWires57_29Suffix0, orbitChoiceFast elevenFourShape57 elevenFourFix57_29 801 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape57 elevenFourFix57_29 801 q) elevenFourWires57_29_0 elevenFourWires57_29_1 elevenFourOrbitOK57_29_0 elevenFourOrbitOK57_29_1

theorem elevenFourOrbitOK57_29 : ∀ q∈elevenFourWires57_29, orbitChoiceValid elevenFourShape57 elevenFourFix57_29 801 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourShape57 elevenFourFix57_29 801 q (by decide +kernel) (elevenFourOrbitOK57_29Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
