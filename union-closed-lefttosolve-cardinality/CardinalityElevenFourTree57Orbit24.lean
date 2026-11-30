import CardinalityElevenFourTree57Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourOrbitOK57_24_0 : ∀ q∈elevenFourWires57_24_0, orbitChoiceFast elevenFourShape57 elevenFourFix57_24 352 q := by decide +kernel
private theorem elevenFourOrbitOK57_24_1 : ∀ q∈elevenFourWires57_24_1, orbitChoiceFast elevenFourShape57 elevenFourFix57_24 352 q := by decide +kernel
private theorem elevenFourOrbitOK57_24Suffix0 : ∀ q∈elevenFourWires57_24Suffix0, orbitChoiceFast elevenFourShape57 elevenFourFix57_24 352 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourShape57 elevenFourFix57_24 352 q) elevenFourWires57_24_0 elevenFourWires57_24_1 elevenFourOrbitOK57_24_0 elevenFourOrbitOK57_24_1

theorem elevenFourOrbitOK57_24 : ∀ q∈elevenFourWires57_24, orbitChoiceValid elevenFourShape57 elevenFourFix57_24 352 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourShape57 elevenFourFix57_24 352 q (by decide +kernel) (elevenFourOrbitOK57_24Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
