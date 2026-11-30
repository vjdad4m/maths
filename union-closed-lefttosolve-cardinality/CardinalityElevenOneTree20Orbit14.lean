import CardinalityElevenOneTree20Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenOneOrbitOK20_14_0 : ∀ q∈elevenOneWires20_14_0, orbitChoiceFast elevenOneShape20 elevenOneFix20_14 289 q := by decide +kernel
private theorem elevenOneOrbitOK20_14_1 : ∀ q∈elevenOneWires20_14_1, orbitChoiceFast elevenOneShape20 elevenOneFix20_14 289 q := by decide +kernel
private theorem elevenOneOrbitOK20_14Suffix0 : ∀ q∈elevenOneWires20_14Suffix0, orbitChoiceFast elevenOneShape20 elevenOneFix20_14 289 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenOneShape20 elevenOneFix20_14 289 q) elevenOneWires20_14_0 elevenOneWires20_14_1 elevenOneOrbitOK20_14_0 elevenOneOrbitOK20_14_1

theorem elevenOneOrbitOK20_14 : ∀ q∈elevenOneWires20_14, orbitChoiceValid elevenOneShape20 elevenOneFix20_14 289 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenOneShape20 elevenOneFix20_14 289 q (by decide +kernel) (elevenOneOrbitOK20_14Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
