import CardinalityElevenThreeTree127Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenThreeOrbitOK127_16_0 : ∀ q∈elevenThreeWires127_16_0, orbitChoiceFast elevenThreeShape127 elevenThreeFix127_16 296 q := by decide +kernel
private theorem elevenThreeOrbitOK127_16_1 : ∀ q∈elevenThreeWires127_16_1, orbitChoiceFast elevenThreeShape127 elevenThreeFix127_16 296 q := by decide +kernel
private theorem elevenThreeOrbitOK127_16Suffix0 : ∀ q∈elevenThreeWires127_16Suffix0, orbitChoiceFast elevenThreeShape127 elevenThreeFix127_16 296 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenThreeShape127 elevenThreeFix127_16 296 q) elevenThreeWires127_16_0 elevenThreeWires127_16_1 elevenThreeOrbitOK127_16_0 elevenThreeOrbitOK127_16_1

theorem elevenThreeOrbitOK127_16 : ∀ q∈elevenThreeWires127_16, orbitChoiceValid elevenThreeShape127 elevenThreeFix127_16 296 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenThreeShape127 elevenThreeFix127_16 296 q (by decide +kernel) (elevenThreeOrbitOK127_16Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
