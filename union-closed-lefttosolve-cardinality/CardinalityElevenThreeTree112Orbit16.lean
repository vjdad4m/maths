import CardinalityElevenThreeTree112Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK112_16_0 : ∀ q∈elevenThreeWires112_16_0, orbitChoiceFast elevenThreeShape112 elevenThreeFix112_16 712 q := by decide +kernel
private theorem elevenThreeOrbitOK112_16_1 : ∀ q∈elevenThreeWires112_16_1, orbitChoiceFast elevenThreeShape112 elevenThreeFix112_16 712 q := by decide +kernel
private theorem elevenThreeOrbitOK112_16Suffix0 : ∀ q∈elevenThreeWires112_16Suffix0, orbitChoiceFast elevenThreeShape112 elevenThreeFix112_16 712 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape112 elevenThreeFix112_16 712 q) elevenThreeWires112_16_0 elevenThreeWires112_16_1 elevenThreeOrbitOK112_16_0 elevenThreeOrbitOK112_16_1

theorem elevenThreeOrbitOK112_16 : ∀ q∈elevenThreeWires112_16, orbitChoiceValid elevenThreeShape112 elevenThreeFix112_16 712 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape112 elevenThreeFix112_16 712 q (by decide +kernel) (elevenThreeOrbitOK112_16Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
