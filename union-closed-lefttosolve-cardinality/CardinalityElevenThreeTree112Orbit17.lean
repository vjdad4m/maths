import CardinalityElevenThreeTree112Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK112_17_0 : ∀ q∈elevenThreeWires112_17_0, orbitChoiceFast elevenThreeShape112 elevenThreeFix112_17 585 q := by decide +kernel
private theorem elevenThreeOrbitOK112_17_1 : ∀ q∈elevenThreeWires112_17_1, orbitChoiceFast elevenThreeShape112 elevenThreeFix112_17 585 q := by decide +kernel
private theorem elevenThreeOrbitOK112_17Suffix0 : ∀ q∈elevenThreeWires112_17Suffix0, orbitChoiceFast elevenThreeShape112 elevenThreeFix112_17 585 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape112 elevenThreeFix112_17 585 q) elevenThreeWires112_17_0 elevenThreeWires112_17_1 elevenThreeOrbitOK112_17_0 elevenThreeOrbitOK112_17_1

theorem elevenThreeOrbitOK112_17 : ∀ q∈elevenThreeWires112_17, orbitChoiceValid elevenThreeShape112 elevenThreeFix112_17 585 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape112 elevenThreeFix112_17 585 q (by decide +kernel) (elevenThreeOrbitOK112_17Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
