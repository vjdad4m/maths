import CardinalityElevenOneTree57Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenOneOrbitOK57_2_0 : ∀ q∈elevenOneWires57_2_0, orbitChoiceFast elevenOneShape57 elevenOneFix57_2 25 q := by decide +kernel
private theorem elevenOneOrbitOK57_2_1 : ∀ q∈elevenOneWires57_2_1, orbitChoiceFast elevenOneShape57 elevenOneFix57_2 25 q := by decide +kernel
private theorem elevenOneOrbitOK57_2Suffix0 : ∀ q∈elevenOneWires57_2Suffix0, orbitChoiceFast elevenOneShape57 elevenOneFix57_2 25 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenOneShape57 elevenOneFix57_2 25 q) elevenOneWires57_2_0 elevenOneWires57_2_1 elevenOneOrbitOK57_2_0 elevenOneOrbitOK57_2_1

theorem elevenOneOrbitOK57_2 : ∀ q∈elevenOneWires57_2, orbitChoiceValid elevenOneShape57 elevenOneFix57_2 25 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenOneShape57 elevenOneFix57_2 25 q (by decide +kernel) (elevenOneOrbitOK57_2Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
