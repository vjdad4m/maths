import CardinalityElevenOneTree20Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenOneOrbitOK20_3_0 : ∀ q∈elevenOneWires20_3_0, orbitChoiceFast elevenOneShape20 elevenOneFix20_3 97 q := by decide +kernel
private theorem elevenOneOrbitOK20_3_1 : ∀ q∈elevenOneWires20_3_1, orbitChoiceFast elevenOneShape20 elevenOneFix20_3 97 q := by decide +kernel
private theorem elevenOneOrbitOK20_3Suffix0 : ∀ q∈elevenOneWires20_3Suffix0, orbitChoiceFast elevenOneShape20 elevenOneFix20_3 97 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenOneShape20 elevenOneFix20_3 97 q) elevenOneWires20_3_0 elevenOneWires20_3_1 elevenOneOrbitOK20_3_0 elevenOneOrbitOK20_3_1

theorem elevenOneOrbitOK20_3 : ∀ q∈elevenOneWires20_3, orbitChoiceValid elevenOneShape20 elevenOneFix20_3 97 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenOneShape20 elevenOneFix20_3 97 q (by decide +kernel) (elevenOneOrbitOK20_3Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
