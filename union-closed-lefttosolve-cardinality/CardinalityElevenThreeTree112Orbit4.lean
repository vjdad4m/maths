import CardinalityElevenThreeTree112Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK112_4_0 : ∀ q∈elevenThreeWires112_4_0, orbitChoiceFast elevenThreeShape112 elevenThreeFix112_4 204 q := by decide +kernel
private theorem elevenThreeOrbitOK112_4_1 : ∀ q∈elevenThreeWires112_4_1, orbitChoiceFast elevenThreeShape112 elevenThreeFix112_4 204 q := by decide +kernel
private theorem elevenThreeOrbitOK112_4_2 : ∀ q∈elevenThreeWires112_4_2, orbitChoiceFast elevenThreeShape112 elevenThreeFix112_4 204 q := by decide +kernel
private theorem elevenThreeOrbitOK112_4_3 : ∀ q∈elevenThreeWires112_4_3, orbitChoiceFast elevenThreeShape112 elevenThreeFix112_4 204 q := by decide +kernel
private theorem elevenThreeOrbitOK112_4Suffix2 : ∀ q∈elevenThreeWires112_4Suffix2, orbitChoiceFast elevenThreeShape112 elevenThreeFix112_4 204 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape112 elevenThreeFix112_4 204 q) elevenThreeWires112_4_2 elevenThreeWires112_4_3 elevenThreeOrbitOK112_4_2 elevenThreeOrbitOK112_4_3
private theorem elevenThreeOrbitOK112_4Suffix1 : ∀ q∈elevenThreeWires112_4Suffix1, orbitChoiceFast elevenThreeShape112 elevenThreeFix112_4 204 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape112 elevenThreeFix112_4 204 q) elevenThreeWires112_4_1 elevenThreeWires112_4Suffix2 elevenThreeOrbitOK112_4_1 elevenThreeOrbitOK112_4Suffix2
private theorem elevenThreeOrbitOK112_4Suffix0 : ∀ q∈elevenThreeWires112_4Suffix0, orbitChoiceFast elevenThreeShape112 elevenThreeFix112_4 204 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape112 elevenThreeFix112_4 204 q) elevenThreeWires112_4_0 elevenThreeWires112_4Suffix1 elevenThreeOrbitOK112_4_0 elevenThreeOrbitOK112_4Suffix1

theorem elevenThreeOrbitOK112_4 : ∀ q∈elevenThreeWires112_4, orbitChoiceValid elevenThreeShape112 elevenThreeFix112_4 204 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape112 elevenThreeFix112_4 204 q (by decide +kernel) (elevenThreeOrbitOK112_4Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
