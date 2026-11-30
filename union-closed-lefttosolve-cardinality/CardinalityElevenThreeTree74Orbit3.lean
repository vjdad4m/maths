import CardinalityElevenThreeTree74Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK74_3_0 : ∀ q∈elevenThreeWires74_3_0, orbitChoiceFast elevenThreeShape74 elevenThreeFix74_3 56 q := by decide +kernel
private theorem elevenThreeOrbitOK74_3_1 : ∀ q∈elevenThreeWires74_3_1, orbitChoiceFast elevenThreeShape74 elevenThreeFix74_3 56 q := by decide +kernel
private theorem elevenThreeOrbitOK74_3Suffix0 : ∀ q∈elevenThreeWires74_3Suffix0, orbitChoiceFast elevenThreeShape74 elevenThreeFix74_3 56 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape74 elevenThreeFix74_3 56 q) elevenThreeWires74_3_0 elevenThreeWires74_3_1 elevenThreeOrbitOK74_3_0 elevenThreeOrbitOK74_3_1

theorem elevenThreeOrbitOK74_3 : ∀ q∈elevenThreeWires74_3, orbitChoiceValid elevenThreeShape74 elevenThreeFix74_3 56 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape74 elevenThreeFix74_3 56 q (by decide +kernel) (elevenThreeOrbitOK74_3Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
