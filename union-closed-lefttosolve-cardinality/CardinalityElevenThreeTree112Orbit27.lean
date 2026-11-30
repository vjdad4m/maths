import CardinalityElevenThreeTree112Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK112_27_0 : ∀ q∈elevenThreeWires112_27_0, orbitChoiceFast elevenThreeShape112 elevenThreeFix112_27 329 q := by decide +kernel
private theorem elevenThreeOrbitOK112_27_1 : ∀ q∈elevenThreeWires112_27_1, orbitChoiceFast elevenThreeShape112 elevenThreeFix112_27 329 q := by decide +kernel
private theorem elevenThreeOrbitOK112_27Suffix0 : ∀ q∈elevenThreeWires112_27Suffix0, orbitChoiceFast elevenThreeShape112 elevenThreeFix112_27 329 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape112 elevenThreeFix112_27 329 q) elevenThreeWires112_27_0 elevenThreeWires112_27_1 elevenThreeOrbitOK112_27_0 elevenThreeOrbitOK112_27_1

theorem elevenThreeOrbitOK112_27 : ∀ q∈elevenThreeWires112_27, orbitChoiceValid elevenThreeShape112 elevenThreeFix112_27 329 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape112 elevenThreeFix112_27 329 q (by decide +kernel) (elevenThreeOrbitOK112_27Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
