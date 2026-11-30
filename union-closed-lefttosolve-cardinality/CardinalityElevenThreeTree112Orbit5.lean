import CardinalityElevenThreeTree112Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK112_5_0 : ∀ q∈elevenThreeWires112_5_0, orbitChoiceFast elevenThreeShape112 elevenThreeFix112_5 76 q := by decide +kernel
private theorem elevenThreeOrbitOK112_5_1 : ∀ q∈elevenThreeWires112_5_1, orbitChoiceFast elevenThreeShape112 elevenThreeFix112_5 76 q := by decide +kernel
private theorem elevenThreeOrbitOK112_5Suffix0 : ∀ q∈elevenThreeWires112_5Suffix0, orbitChoiceFast elevenThreeShape112 elevenThreeFix112_5 76 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape112 elevenThreeFix112_5 76 q) elevenThreeWires112_5_0 elevenThreeWires112_5_1 elevenThreeOrbitOK112_5_0 elevenThreeOrbitOK112_5_1

theorem elevenThreeOrbitOK112_5 : ∀ q∈elevenThreeWires112_5, orbitChoiceValid elevenThreeShape112 elevenThreeFix112_5 76 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape112 elevenThreeFix112_5 76 q (by decide +kernel) (elevenThreeOrbitOK112_5Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
