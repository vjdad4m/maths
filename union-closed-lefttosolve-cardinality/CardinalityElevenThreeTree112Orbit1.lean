import CardinalityElevenThreeTree112Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK112_1_0 : ∀ q∈elevenThreeWires112_1_0, orbitChoiceFast elevenThreeShape112 elevenThreeFix112_1 196 q := by decide +kernel
private theorem elevenThreeOrbitOK112_1_1 : ∀ q∈elevenThreeWires112_1_1, orbitChoiceFast elevenThreeShape112 elevenThreeFix112_1 196 q := by decide +kernel
private theorem elevenThreeOrbitOK112_1_2 : ∀ q∈elevenThreeWires112_1_2, orbitChoiceFast elevenThreeShape112 elevenThreeFix112_1 196 q := by decide +kernel
private theorem elevenThreeOrbitOK112_1_3 : ∀ q∈elevenThreeWires112_1_3, orbitChoiceFast elevenThreeShape112 elevenThreeFix112_1 196 q := by decide +kernel
private theorem elevenThreeOrbitOK112_1Suffix2 : ∀ q∈elevenThreeWires112_1Suffix2, orbitChoiceFast elevenThreeShape112 elevenThreeFix112_1 196 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape112 elevenThreeFix112_1 196 q) elevenThreeWires112_1_2 elevenThreeWires112_1_3 elevenThreeOrbitOK112_1_2 elevenThreeOrbitOK112_1_3
private theorem elevenThreeOrbitOK112_1Suffix1 : ∀ q∈elevenThreeWires112_1Suffix1, orbitChoiceFast elevenThreeShape112 elevenThreeFix112_1 196 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape112 elevenThreeFix112_1 196 q) elevenThreeWires112_1_1 elevenThreeWires112_1Suffix2 elevenThreeOrbitOK112_1_1 elevenThreeOrbitOK112_1Suffix2
private theorem elevenThreeOrbitOK112_1Suffix0 : ∀ q∈elevenThreeWires112_1Suffix0, orbitChoiceFast elevenThreeShape112 elevenThreeFix112_1 196 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape112 elevenThreeFix112_1 196 q) elevenThreeWires112_1_0 elevenThreeWires112_1Suffix1 elevenThreeOrbitOK112_1_0 elevenThreeOrbitOK112_1Suffix1

theorem elevenThreeOrbitOK112_1 : ∀ q∈elevenThreeWires112_1, orbitChoiceValid elevenThreeShape112 elevenThreeFix112_1 196 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape112 elevenThreeFix112_1 196 q (by decide +kernel) (elevenThreeOrbitOK112_1Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
