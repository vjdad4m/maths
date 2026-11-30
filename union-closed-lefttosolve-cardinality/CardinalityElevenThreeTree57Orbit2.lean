import CardinalityElevenThreeTree57Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK57_2_0 : ∀ q∈elevenThreeWires57_2_0, orbitChoiceFast elevenThreeShape57 elevenThreeFix57_2 393 q := by decide +kernel
private theorem elevenThreeOrbitOK57_2_1 : ∀ q∈elevenThreeWires57_2_1, orbitChoiceFast elevenThreeShape57 elevenThreeFix57_2 393 q := by decide +kernel
private theorem elevenThreeOrbitOK57_2_2 : ∀ q∈elevenThreeWires57_2_2, orbitChoiceFast elevenThreeShape57 elevenThreeFix57_2 393 q := by decide +kernel
private theorem elevenThreeOrbitOK57_2Suffix1 : ∀ q∈elevenThreeWires57_2Suffix1, orbitChoiceFast elevenThreeShape57 elevenThreeFix57_2 393 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape57 elevenThreeFix57_2 393 q) elevenThreeWires57_2_1 elevenThreeWires57_2_2 elevenThreeOrbitOK57_2_1 elevenThreeOrbitOK57_2_2
private theorem elevenThreeOrbitOK57_2Suffix0 : ∀ q∈elevenThreeWires57_2Suffix0, orbitChoiceFast elevenThreeShape57 elevenThreeFix57_2 393 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape57 elevenThreeFix57_2 393 q) elevenThreeWires57_2_0 elevenThreeWires57_2Suffix1 elevenThreeOrbitOK57_2_0 elevenThreeOrbitOK57_2Suffix1

theorem elevenThreeOrbitOK57_2 : ∀ q∈elevenThreeWires57_2, orbitChoiceValid elevenThreeShape57 elevenThreeFix57_2 393 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape57 elevenThreeFix57_2 393 q (by decide +kernel) (elevenThreeOrbitOK57_2Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
