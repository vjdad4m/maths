import CardinalityElevenThreeTree57Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK57_4_0 : ∀ q∈elevenThreeWires57_4_0, orbitChoiceFast elevenThreeShape57 elevenThreeFix57_4 385 q := by decide +kernel
private theorem elevenThreeOrbitOK57_4_1 : ∀ q∈elevenThreeWires57_4_1, orbitChoiceFast elevenThreeShape57 elevenThreeFix57_4 385 q := by decide +kernel
private theorem elevenThreeOrbitOK57_4Suffix0 : ∀ q∈elevenThreeWires57_4Suffix0, orbitChoiceFast elevenThreeShape57 elevenThreeFix57_4 385 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape57 elevenThreeFix57_4 385 q) elevenThreeWires57_4_0 elevenThreeWires57_4_1 elevenThreeOrbitOK57_4_0 elevenThreeOrbitOK57_4_1

theorem elevenThreeOrbitOK57_4 : ∀ q∈elevenThreeWires57_4, orbitChoiceValid elevenThreeShape57 elevenThreeFix57_4 385 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape57 elevenThreeFix57_4 385 q (by decide +kernel) (elevenThreeOrbitOK57_4Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
