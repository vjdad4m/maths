import CardinalityElevenThreeTree57Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK57_1_0 : ∀ q∈elevenThreeWires57_1_0, orbitChoiceFast elevenThreeShape57 elevenThreeFix57_1 137 q := by decide +kernel
private theorem elevenThreeOrbitOK57_1_1 : ∀ q∈elevenThreeWires57_1_1, orbitChoiceFast elevenThreeShape57 elevenThreeFix57_1 137 q := by decide +kernel
private theorem elevenThreeOrbitOK57_1Suffix0 : ∀ q∈elevenThreeWires57_1Suffix0, orbitChoiceFast elevenThreeShape57 elevenThreeFix57_1 137 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape57 elevenThreeFix57_1 137 q) elevenThreeWires57_1_0 elevenThreeWires57_1_1 elevenThreeOrbitOK57_1_0 elevenThreeOrbitOK57_1_1

theorem elevenThreeOrbitOK57_1 : ∀ q∈elevenThreeWires57_1, orbitChoiceValid elevenThreeShape57 elevenThreeFix57_1 137 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape57 elevenThreeFix57_1 137 q (by decide +kernel) (elevenThreeOrbitOK57_1Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
