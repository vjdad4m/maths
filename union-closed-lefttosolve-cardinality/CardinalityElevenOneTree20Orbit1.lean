import CardinalityElevenOneTree20Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenOneOrbitOK20_1_0 : ∀ q∈elevenOneWires20_1_0, orbitChoiceFast elevenOneShape20 elevenOneFix20_1 224 q := by decide +kernel
private theorem elevenOneOrbitOK20_1_1 : ∀ q∈elevenOneWires20_1_1, orbitChoiceFast elevenOneShape20 elevenOneFix20_1 224 q := by decide +kernel
private theorem elevenOneOrbitOK20_1_2 : ∀ q∈elevenOneWires20_1_2, orbitChoiceFast elevenOneShape20 elevenOneFix20_1 224 q := by decide +kernel
private theorem elevenOneOrbitOK20_1Suffix1 : ∀ q∈elevenOneWires20_1Suffix1, orbitChoiceFast elevenOneShape20 elevenOneFix20_1 224 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenOneShape20 elevenOneFix20_1 224 q) elevenOneWires20_1_1 elevenOneWires20_1_2 elevenOneOrbitOK20_1_1 elevenOneOrbitOK20_1_2
private theorem elevenOneOrbitOK20_1Suffix0 : ∀ q∈elevenOneWires20_1Suffix0, orbitChoiceFast elevenOneShape20 elevenOneFix20_1 224 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenOneShape20 elevenOneFix20_1 224 q) elevenOneWires20_1_0 elevenOneWires20_1Suffix1 elevenOneOrbitOK20_1_0 elevenOneOrbitOK20_1Suffix1

theorem elevenOneOrbitOK20_1 : ∀ q∈elevenOneWires20_1, orbitChoiceValid elevenOneShape20 elevenOneFix20_1 224 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenOneShape20 elevenOneFix20_1 224 q (by decide +kernel) (elevenOneOrbitOK20_1Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
