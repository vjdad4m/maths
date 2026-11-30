import CardinalityElevenOneTree20Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenOneOrbitOK20_4_0 : ∀ q∈elevenOneWires20_4_0, orbitChoiceFast elevenOneShape20 elevenOneFix20_4 480 q := by decide +kernel
private theorem elevenOneOrbitOK20_4_1 : ∀ q∈elevenOneWires20_4_1, orbitChoiceFast elevenOneShape20 elevenOneFix20_4 480 q := by decide +kernel
private theorem elevenOneOrbitOK20_4Suffix0 : ∀ q∈elevenOneWires20_4Suffix0, orbitChoiceFast elevenOneShape20 elevenOneFix20_4 480 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenOneShape20 elevenOneFix20_4 480 q) elevenOneWires20_4_0 elevenOneWires20_4_1 elevenOneOrbitOK20_4_0 elevenOneOrbitOK20_4_1

theorem elevenOneOrbitOK20_4 : ∀ q∈elevenOneWires20_4, orbitChoiceValid elevenOneShape20 elevenOneFix20_4 480 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenOneShape20 elevenOneFix20_4 480 q (by decide +kernel) (elevenOneOrbitOK20_4Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
