import CardinalityElevenThreeTree112Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK112_25_0 : ∀ q∈elevenThreeWires112_25_0, orbitChoiceFast elevenThreeShape112 elevenThreeFix112_25 328 q := by decide +kernel
private theorem elevenThreeOrbitOK112_25_1 : ∀ q∈elevenThreeWires112_25_1, orbitChoiceFast elevenThreeShape112 elevenThreeFix112_25 328 q := by decide +kernel
private theorem elevenThreeOrbitOK112_25Suffix0 : ∀ q∈elevenThreeWires112_25Suffix0, orbitChoiceFast elevenThreeShape112 elevenThreeFix112_25 328 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape112 elevenThreeFix112_25 328 q) elevenThreeWires112_25_0 elevenThreeWires112_25_1 elevenThreeOrbitOK112_25_0 elevenThreeOrbitOK112_25_1

theorem elevenThreeOrbitOK112_25 : ∀ q∈elevenThreeWires112_25, orbitChoiceValid elevenThreeShape112 elevenThreeFix112_25 328 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape112 elevenThreeFix112_25 328 q (by decide +kernel) (elevenThreeOrbitOK112_25Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
