import CardinalityElevenThreeTree74Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK74_2_0 : ∀ q∈elevenThreeWires74_2_0, orbitChoiceFast elevenThreeShape74 elevenThreeFix74_2 57 q := by decide +kernel
private theorem elevenThreeOrbitOK74_2_1 : ∀ q∈elevenThreeWires74_2_1, orbitChoiceFast elevenThreeShape74 elevenThreeFix74_2 57 q := by decide +kernel
private theorem elevenThreeOrbitOK74_2_2 : ∀ q∈elevenThreeWires74_2_2, orbitChoiceFast elevenThreeShape74 elevenThreeFix74_2 57 q := by decide +kernel
private theorem elevenThreeOrbitOK74_2Suffix1 : ∀ q∈elevenThreeWires74_2Suffix1, orbitChoiceFast elevenThreeShape74 elevenThreeFix74_2 57 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape74 elevenThreeFix74_2 57 q) elevenThreeWires74_2_1 elevenThreeWires74_2_2 elevenThreeOrbitOK74_2_1 elevenThreeOrbitOK74_2_2
private theorem elevenThreeOrbitOK74_2Suffix0 : ∀ q∈elevenThreeWires74_2Suffix0, orbitChoiceFast elevenThreeShape74 elevenThreeFix74_2 57 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape74 elevenThreeFix74_2 57 q) elevenThreeWires74_2_0 elevenThreeWires74_2Suffix1 elevenThreeOrbitOK74_2_0 elevenThreeOrbitOK74_2Suffix1

theorem elevenThreeOrbitOK74_2 : ∀ q∈elevenThreeWires74_2, orbitChoiceValid elevenThreeShape74 elevenThreeFix74_2 57 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape74 elevenThreeFix74_2 57 q (by decide +kernel) (elevenThreeOrbitOK74_2Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
