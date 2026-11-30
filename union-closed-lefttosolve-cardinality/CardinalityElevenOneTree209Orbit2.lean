import CardinalityElevenOneTree209Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenOneOrbitOK209_2_0 : ∀ q∈elevenOneWires209_2_0, orbitChoiceFast elevenOneShape209 elevenOneFix209_2 1542 q := by decide +kernel
private theorem elevenOneOrbitOK209_2_1 : ∀ q∈elevenOneWires209_2_1, orbitChoiceFast elevenOneShape209 elevenOneFix209_2 1542 q := by decide +kernel
private theorem elevenOneOrbitOK209_2Suffix0 : ∀ q∈elevenOneWires209_2Suffix0, orbitChoiceFast elevenOneShape209 elevenOneFix209_2 1542 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenOneShape209 elevenOneFix209_2 1542 q) elevenOneWires209_2_0 elevenOneWires209_2_1 elevenOneOrbitOK209_2_0 elevenOneOrbitOK209_2_1

theorem elevenOneOrbitOK209_2 : ∀ q∈elevenOneWires209_2, orbitChoiceValid elevenOneShape209 elevenOneFix209_2 1542 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenOneShape209 elevenOneFix209_2 1542 q (by decide +kernel) (elevenOneOrbitOK209_2Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
