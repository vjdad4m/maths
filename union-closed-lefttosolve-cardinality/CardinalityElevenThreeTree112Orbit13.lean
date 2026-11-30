import CardinalityElevenThreeTree112Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK112_13_0 : ∀ q∈elevenThreeWires112_13_0, orbitChoiceFast elevenThreeShape112 elevenThreeFix112_13 332 q := by decide +kernel
private theorem elevenThreeOrbitOK112_13_1 : ∀ q∈elevenThreeWires112_13_1, orbitChoiceFast elevenThreeShape112 elevenThreeFix112_13 332 q := by decide +kernel
private theorem elevenThreeOrbitOK112_13Suffix0 : ∀ q∈elevenThreeWires112_13Suffix0, orbitChoiceFast elevenThreeShape112 elevenThreeFix112_13 332 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape112 elevenThreeFix112_13 332 q) elevenThreeWires112_13_0 elevenThreeWires112_13_1 elevenThreeOrbitOK112_13_0 elevenThreeOrbitOK112_13_1

theorem elevenThreeOrbitOK112_13 : ∀ q∈elevenThreeWires112_13, orbitChoiceValid elevenThreeShape112 elevenThreeFix112_13 332 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape112 elevenThreeFix112_13 332 q (by decide +kernel) (elevenThreeOrbitOK112_13Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
