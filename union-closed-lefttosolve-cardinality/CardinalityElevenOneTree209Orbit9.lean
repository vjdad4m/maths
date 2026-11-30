import CardinalityElevenOneTree209Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenOneOrbitOK209_9_0 : ∀ q∈elevenOneWires209_9_0, orbitChoiceFast elevenOneShape209 elevenOneFix209_9 1554 q := by decide +kernel
private theorem elevenOneOrbitOK209_9_1 : ∀ q∈elevenOneWires209_9_1, orbitChoiceFast elevenOneShape209 elevenOneFix209_9 1554 q := by decide +kernel
private theorem elevenOneOrbitOK209_9Suffix0 : ∀ q∈elevenOneWires209_9Suffix0, orbitChoiceFast elevenOneShape209 elevenOneFix209_9 1554 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenOneShape209 elevenOneFix209_9 1554 q) elevenOneWires209_9_0 elevenOneWires209_9_1 elevenOneOrbitOK209_9_0 elevenOneOrbitOK209_9_1

theorem elevenOneOrbitOK209_9 : ∀ q∈elevenOneWires209_9, orbitChoiceValid elevenOneShape209 elevenOneFix209_9 1554 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenOneShape209 elevenOneFix209_9 1554 q (by decide +kernel) (elevenOneOrbitOK209_9Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
