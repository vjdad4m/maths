import CardinalityElevenOneTree20Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenOneOrbitOK20_13_0 : ∀ q∈elevenOneWires20_13_0, orbitChoiceFast elevenOneShape20 elevenOneFix20_13 800 q := by decide +kernel
private theorem elevenOneOrbitOK20_13_1 : ∀ q∈elevenOneWires20_13_1, orbitChoiceFast elevenOneShape20 elevenOneFix20_13 800 q := by decide +kernel
private theorem elevenOneOrbitOK20_13Suffix0 : ∀ q∈elevenOneWires20_13Suffix0, orbitChoiceFast elevenOneShape20 elevenOneFix20_13 800 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenOneShape20 elevenOneFix20_13 800 q) elevenOneWires20_13_0 elevenOneWires20_13_1 elevenOneOrbitOK20_13_0 elevenOneOrbitOK20_13_1

theorem elevenOneOrbitOK20_13 : ∀ q∈elevenOneWires20_13, orbitChoiceValid elevenOneShape20 elevenOneFix20_13 800 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenOneShape20 elevenOneFix20_13 800 q (by decide +kernel) (elevenOneOrbitOK20_13Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
