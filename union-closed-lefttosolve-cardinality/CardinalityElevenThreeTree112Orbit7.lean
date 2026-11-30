import CardinalityElevenThreeTree112Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK112_7_0 : ∀ q∈elevenThreeWires112_7_0, orbitChoiceFast elevenThreeShape112 elevenThreeFix112_7 77 q := by decide +kernel
private theorem elevenThreeOrbitOK112_7_1 : ∀ q∈elevenThreeWires112_7_1, orbitChoiceFast elevenThreeShape112 elevenThreeFix112_7 77 q := by decide +kernel
private theorem elevenThreeOrbitOK112_7Suffix0 : ∀ q∈elevenThreeWires112_7Suffix0, orbitChoiceFast elevenThreeShape112 elevenThreeFix112_7 77 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape112 elevenThreeFix112_7 77 q) elevenThreeWires112_7_0 elevenThreeWires112_7_1 elevenThreeOrbitOK112_7_0 elevenThreeOrbitOK112_7_1

theorem elevenThreeOrbitOK112_7 : ∀ q∈elevenThreeWires112_7, orbitChoiceValid elevenThreeShape112 elevenThreeFix112_7 77 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape112 elevenThreeFix112_7 77 q (by decide +kernel) (elevenThreeOrbitOK112_7Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
