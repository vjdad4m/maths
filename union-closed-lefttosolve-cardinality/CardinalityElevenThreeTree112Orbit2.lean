import CardinalityElevenThreeTree112Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK112_2_0 : ∀ q∈elevenThreeWires112_2_0, orbitChoiceFast elevenThreeShape112 elevenThreeFix112_2 452 q := by decide +kernel
private theorem elevenThreeOrbitOK112_2_1 : ∀ q∈elevenThreeWires112_2_1, orbitChoiceFast elevenThreeShape112 elevenThreeFix112_2 452 q := by decide +kernel
private theorem elevenThreeOrbitOK112_2_2 : ∀ q∈elevenThreeWires112_2_2, orbitChoiceFast elevenThreeShape112 elevenThreeFix112_2 452 q := by decide +kernel
private theorem elevenThreeOrbitOK112_2_3 : ∀ q∈elevenThreeWires112_2_3, orbitChoiceFast elevenThreeShape112 elevenThreeFix112_2 452 q := by decide +kernel
private theorem elevenThreeOrbitOK112_2Suffix2 : ∀ q∈elevenThreeWires112_2Suffix2, orbitChoiceFast elevenThreeShape112 elevenThreeFix112_2 452 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape112 elevenThreeFix112_2 452 q) elevenThreeWires112_2_2 elevenThreeWires112_2_3 elevenThreeOrbitOK112_2_2 elevenThreeOrbitOK112_2_3
private theorem elevenThreeOrbitOK112_2Suffix1 : ∀ q∈elevenThreeWires112_2Suffix1, orbitChoiceFast elevenThreeShape112 elevenThreeFix112_2 452 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape112 elevenThreeFix112_2 452 q) elevenThreeWires112_2_1 elevenThreeWires112_2Suffix2 elevenThreeOrbitOK112_2_1 elevenThreeOrbitOK112_2Suffix2
private theorem elevenThreeOrbitOK112_2Suffix0 : ∀ q∈elevenThreeWires112_2Suffix0, orbitChoiceFast elevenThreeShape112 elevenThreeFix112_2 452 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape112 elevenThreeFix112_2 452 q) elevenThreeWires112_2_0 elevenThreeWires112_2Suffix1 elevenThreeOrbitOK112_2_0 elevenThreeOrbitOK112_2Suffix1

theorem elevenThreeOrbitOK112_2 : ∀ q∈elevenThreeWires112_2, orbitChoiceValid elevenThreeShape112 elevenThreeFix112_2 452 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape112 elevenThreeFix112_2 452 q (by decide +kernel) (elevenThreeOrbitOK112_2Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
