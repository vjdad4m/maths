import CardinalityElevenThreeTree112Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK112_6_0 : ∀ q∈elevenThreeWires112_6_0, orbitChoiceFast elevenThreeShape112 elevenThreeFix112_6 69 q := by decide +kernel
private theorem elevenThreeOrbitOK112_6_1 : ∀ q∈elevenThreeWires112_6_1, orbitChoiceFast elevenThreeShape112 elevenThreeFix112_6 69 q := by decide +kernel
private theorem elevenThreeOrbitOK112_6Suffix0 : ∀ q∈elevenThreeWires112_6Suffix0, orbitChoiceFast elevenThreeShape112 elevenThreeFix112_6 69 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape112 elevenThreeFix112_6 69 q) elevenThreeWires112_6_0 elevenThreeWires112_6_1 elevenThreeOrbitOK112_6_0 elevenThreeOrbitOK112_6_1

theorem elevenThreeOrbitOK112_6 : ∀ q∈elevenThreeWires112_6, orbitChoiceValid elevenThreeShape112 elevenThreeFix112_6 69 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape112 elevenThreeFix112_6 69 q (by decide +kernel) (elevenThreeOrbitOK112_6Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
