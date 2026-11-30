import CardinalityElevenOneTree20Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenOneOrbitOK20_9_0 : ∀ q∈elevenOneWires20_9_0, orbitChoiceFast elevenOneShape20 elevenOneFix20_9 864 q := by decide +kernel
private theorem elevenOneOrbitOK20_9_1 : ∀ q∈elevenOneWires20_9_1, orbitChoiceFast elevenOneShape20 elevenOneFix20_9 864 q := by decide +kernel
private theorem elevenOneOrbitOK20_9Suffix0 : ∀ q∈elevenOneWires20_9Suffix0, orbitChoiceFast elevenOneShape20 elevenOneFix20_9 864 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenOneShape20 elevenOneFix20_9 864 q) elevenOneWires20_9_0 elevenOneWires20_9_1 elevenOneOrbitOK20_9_0 elevenOneOrbitOK20_9_1

theorem elevenOneOrbitOK20_9 : ∀ q∈elevenOneWires20_9, orbitChoiceValid elevenOneShape20 elevenOneFix20_9 864 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenOneShape20 elevenOneFix20_9 864 q (by decide +kernel) (elevenOneOrbitOK20_9Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
