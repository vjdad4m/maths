import CardinalityElevenThreeTree57Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK57_3_0 : ∀ q∈elevenThreeWires57_3_0, orbitChoiceFast elevenThreeShape57 elevenThreeFix57_3 392 q := by decide +kernel
private theorem elevenThreeOrbitOK57_3_1 : ∀ q∈elevenThreeWires57_3_1, orbitChoiceFast elevenThreeShape57 elevenThreeFix57_3 392 q := by decide +kernel
private theorem elevenThreeOrbitOK57_3Suffix0 : ∀ q∈elevenThreeWires57_3Suffix0, orbitChoiceFast elevenThreeShape57 elevenThreeFix57_3 392 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape57 elevenThreeFix57_3 392 q) elevenThreeWires57_3_0 elevenThreeWires57_3_1 elevenThreeOrbitOK57_3_0 elevenThreeOrbitOK57_3_1

theorem elevenThreeOrbitOK57_3 : ∀ q∈elevenThreeWires57_3, orbitChoiceValid elevenThreeShape57 elevenThreeFix57_3 392 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape57 elevenThreeFix57_3 392 q (by decide +kernel) (elevenThreeOrbitOK57_3Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
