import CardinalityElevenThreeTree69Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK69_7_0 : ∀ q∈elevenThreeWires69_7_0, orbitChoiceFast elevenThreeShape69 elevenThreeFix69_7 1561 q := by decide +kernel
private theorem elevenThreeOrbitOK69_7_1 : ∀ q∈elevenThreeWires69_7_1, orbitChoiceFast elevenThreeShape69 elevenThreeFix69_7 1561 q := by decide +kernel
private theorem elevenThreeOrbitOK69_7Suffix0 : ∀ q∈elevenThreeWires69_7Suffix0, orbitChoiceFast elevenThreeShape69 elevenThreeFix69_7 1561 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape69 elevenThreeFix69_7 1561 q) elevenThreeWires69_7_0 elevenThreeWires69_7_1 elevenThreeOrbitOK69_7_0 elevenThreeOrbitOK69_7_1

theorem elevenThreeOrbitOK69_7 : ∀ q∈elevenThreeWires69_7, orbitChoiceValid elevenThreeShape69 elevenThreeFix69_7 1561 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape69 elevenThreeFix69_7 1561 q (by decide +kernel) (elevenThreeOrbitOK69_7Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
