import CardinalityElevenThreeTree74Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK74_1_0 : ∀ q∈elevenThreeWires74_1_0, orbitChoiceFast elevenThreeShape74 elevenThreeFix74_1 25 q := by decide +kernel
private theorem elevenThreeOrbitOK74_1_1 : ∀ q∈elevenThreeWires74_1_1, orbitChoiceFast elevenThreeShape74 elevenThreeFix74_1 25 q := by decide +kernel
private theorem elevenThreeOrbitOK74_1_2 : ∀ q∈elevenThreeWires74_1_2, orbitChoiceFast elevenThreeShape74 elevenThreeFix74_1 25 q := by decide +kernel
private theorem elevenThreeOrbitOK74_1Suffix1 : ∀ q∈elevenThreeWires74_1Suffix1, orbitChoiceFast elevenThreeShape74 elevenThreeFix74_1 25 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape74 elevenThreeFix74_1 25 q) elevenThreeWires74_1_1 elevenThreeWires74_1_2 elevenThreeOrbitOK74_1_1 elevenThreeOrbitOK74_1_2
private theorem elevenThreeOrbitOK74_1Suffix0 : ∀ q∈elevenThreeWires74_1Suffix0, orbitChoiceFast elevenThreeShape74 elevenThreeFix74_1 25 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape74 elevenThreeFix74_1 25 q) elevenThreeWires74_1_0 elevenThreeWires74_1Suffix1 elevenThreeOrbitOK74_1_0 elevenThreeOrbitOK74_1Suffix1

theorem elevenThreeOrbitOK74_1 : ∀ q∈elevenThreeWires74_1, orbitChoiceValid elevenThreeShape74 elevenThreeFix74_1 25 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape74 elevenThreeFix74_1 25 q (by decide +kernel) (elevenThreeOrbitOK74_1Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
