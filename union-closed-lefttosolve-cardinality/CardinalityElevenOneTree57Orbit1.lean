import CardinalityElevenOneTree57Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenOneOrbitOK57_1_0 : ∀ q∈elevenOneWires57_1_0, orbitChoiceFast elevenOneShape57 elevenOneFix57_1 56 q := by decide +kernel
private theorem elevenOneOrbitOK57_1_1 : ∀ q∈elevenOneWires57_1_1, orbitChoiceFast elevenOneShape57 elevenOneFix57_1 56 q := by decide +kernel
private theorem elevenOneOrbitOK57_1Suffix0 : ∀ q∈elevenOneWires57_1Suffix0, orbitChoiceFast elevenOneShape57 elevenOneFix57_1 56 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenOneShape57 elevenOneFix57_1 56 q) elevenOneWires57_1_0 elevenOneWires57_1_1 elevenOneOrbitOK57_1_0 elevenOneOrbitOK57_1_1

theorem elevenOneOrbitOK57_1 : ∀ q∈elevenOneWires57_1, orbitChoiceValid elevenOneShape57 elevenOneFix57_1 56 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenOneShape57 elevenOneFix57_1 56 q (by decide +kernel) (elevenOneOrbitOK57_1Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
