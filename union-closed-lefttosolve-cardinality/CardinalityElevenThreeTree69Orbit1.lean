import CardinalityElevenThreeTree69Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK69_1_0 : ∀ q∈elevenThreeWires69_1_0, orbitChoiceFast elevenThreeShape69 elevenThreeFix69_1 25 q := by decide +kernel
private theorem elevenThreeOrbitOK69_1_1 : ∀ q∈elevenThreeWires69_1_1, orbitChoiceFast elevenThreeShape69 elevenThreeFix69_1 25 q := by decide +kernel
private theorem elevenThreeOrbitOK69_1Suffix0 : ∀ q∈elevenThreeWires69_1Suffix0, orbitChoiceFast elevenThreeShape69 elevenThreeFix69_1 25 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape69 elevenThreeFix69_1 25 q) elevenThreeWires69_1_0 elevenThreeWires69_1_1 elevenThreeOrbitOK69_1_0 elevenThreeOrbitOK69_1_1

theorem elevenThreeOrbitOK69_1 : ∀ q∈elevenThreeWires69_1, orbitChoiceValid elevenThreeShape69 elevenThreeFix69_1 25 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape69 elevenThreeFix69_1 25 q (by decide +kernel) (elevenThreeOrbitOK69_1Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
