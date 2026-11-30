import CardinalityElevenThreeTree112Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK112_3_0 : ∀ q∈elevenThreeWires112_3_0, orbitChoiceFast elevenThreeShape112 elevenThreeFix112_3 197 q := by decide +kernel
private theorem elevenThreeOrbitOK112_3_1 : ∀ q∈elevenThreeWires112_3_1, orbitChoiceFast elevenThreeShape112 elevenThreeFix112_3 197 q := by decide +kernel
private theorem elevenThreeOrbitOK112_3_2 : ∀ q∈elevenThreeWires112_3_2, orbitChoiceFast elevenThreeShape112 elevenThreeFix112_3 197 q := by decide +kernel
private theorem elevenThreeOrbitOK112_3_3 : ∀ q∈elevenThreeWires112_3_3, orbitChoiceFast elevenThreeShape112 elevenThreeFix112_3 197 q := by decide +kernel
private theorem elevenThreeOrbitOK112_3Suffix2 : ∀ q∈elevenThreeWires112_3Suffix2, orbitChoiceFast elevenThreeShape112 elevenThreeFix112_3 197 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape112 elevenThreeFix112_3 197 q) elevenThreeWires112_3_2 elevenThreeWires112_3_3 elevenThreeOrbitOK112_3_2 elevenThreeOrbitOK112_3_3
private theorem elevenThreeOrbitOK112_3Suffix1 : ∀ q∈elevenThreeWires112_3Suffix1, orbitChoiceFast elevenThreeShape112 elevenThreeFix112_3 197 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape112 elevenThreeFix112_3 197 q) elevenThreeWires112_3_1 elevenThreeWires112_3Suffix2 elevenThreeOrbitOK112_3_1 elevenThreeOrbitOK112_3Suffix2
private theorem elevenThreeOrbitOK112_3Suffix0 : ∀ q∈elevenThreeWires112_3Suffix0, orbitChoiceFast elevenThreeShape112 elevenThreeFix112_3 197 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape112 elevenThreeFix112_3 197 q) elevenThreeWires112_3_0 elevenThreeWires112_3Suffix1 elevenThreeOrbitOK112_3_0 elevenThreeOrbitOK112_3Suffix1

theorem elevenThreeOrbitOK112_3 : ∀ q∈elevenThreeWires112_3, orbitChoiceValid elevenThreeShape112 elevenThreeFix112_3 197 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape112 elevenThreeFix112_3 197 q (by decide +kernel) (elevenThreeOrbitOK112_3Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
