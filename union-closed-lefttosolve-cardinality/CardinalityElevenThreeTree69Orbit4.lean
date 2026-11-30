import CardinalityElevenThreeTree69Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK69_4_0 : ∀ q∈elevenThreeWires69_4_0, orbitChoiceFast elevenThreeShape69 elevenThreeFix69_4 409 q := by decide +kernel
private theorem elevenThreeOrbitOK69_4_1 : ∀ q∈elevenThreeWires69_4_1, orbitChoiceFast elevenThreeShape69 elevenThreeFix69_4 409 q := by decide +kernel
private theorem elevenThreeOrbitOK69_4Suffix0 : ∀ q∈elevenThreeWires69_4Suffix0, orbitChoiceFast elevenThreeShape69 elevenThreeFix69_4 409 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape69 elevenThreeFix69_4 409 q) elevenThreeWires69_4_0 elevenThreeWires69_4_1 elevenThreeOrbitOK69_4_0 elevenThreeOrbitOK69_4_1

theorem elevenThreeOrbitOK69_4 : ∀ q∈elevenThreeWires69_4, orbitChoiceValid elevenThreeShape69 elevenThreeFix69_4 409 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape69 elevenThreeFix69_4 409 q (by decide +kernel) (elevenThreeOrbitOK69_4Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
