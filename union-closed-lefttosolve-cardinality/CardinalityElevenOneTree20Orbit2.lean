import CardinalityElevenOneTree20Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenOneOrbitOK20_2_0 : ∀ q∈elevenOneWires20_2_0, orbitChoiceFast elevenOneShape20 elevenOneFix20_2 225 q := by decide +kernel
private theorem elevenOneOrbitOK20_2_1 : ∀ q∈elevenOneWires20_2_1, orbitChoiceFast elevenOneShape20 elevenOneFix20_2 225 q := by decide +kernel
private theorem elevenOneOrbitOK20_2_2 : ∀ q∈elevenOneWires20_2_2, orbitChoiceFast elevenOneShape20 elevenOneFix20_2 225 q := by decide +kernel
private theorem elevenOneOrbitOK20_2Suffix1 : ∀ q∈elevenOneWires20_2Suffix1, orbitChoiceFast elevenOneShape20 elevenOneFix20_2 225 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenOneShape20 elevenOneFix20_2 225 q) elevenOneWires20_2_1 elevenOneWires20_2_2 elevenOneOrbitOK20_2_1 elevenOneOrbitOK20_2_2
private theorem elevenOneOrbitOK20_2Suffix0 : ∀ q∈elevenOneWires20_2Suffix0, orbitChoiceFast elevenOneShape20 elevenOneFix20_2 225 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenOneShape20 elevenOneFix20_2 225 q) elevenOneWires20_2_0 elevenOneWires20_2Suffix1 elevenOneOrbitOK20_2_0 elevenOneOrbitOK20_2Suffix1

theorem elevenOneOrbitOK20_2 : ∀ q∈elevenOneWires20_2, orbitChoiceValid elevenOneShape20 elevenOneFix20_2 225 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenOneShape20 elevenOneFix20_2 225 q (by decide +kernel) (elevenOneOrbitOK20_2Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
