import CardinalityElevenOneTree20Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenOneOrbitOK20_8_0 : ∀ q∈elevenOneWires20_8_0, orbitChoiceFast elevenOneShape20 elevenOneFix20_8 289 q := by decide +kernel
private theorem elevenOneOrbitOK20_8_1 : ∀ q∈elevenOneWires20_8_1, orbitChoiceFast elevenOneShape20 elevenOneFix20_8 289 q := by decide +kernel
private theorem elevenOneOrbitOK20_8Suffix0 : ∀ q∈elevenOneWires20_8Suffix0, orbitChoiceFast elevenOneShape20 elevenOneFix20_8 289 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenOneShape20 elevenOneFix20_8 289 q) elevenOneWires20_8_0 elevenOneWires20_8_1 elevenOneOrbitOK20_8_0 elevenOneOrbitOK20_8_1

theorem elevenOneOrbitOK20_8 : ∀ q∈elevenOneWires20_8, orbitChoiceValid elevenOneShape20 elevenOneFix20_8 289 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenOneShape20 elevenOneFix20_8 289 q (by decide +kernel) (elevenOneOrbitOK20_8Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
