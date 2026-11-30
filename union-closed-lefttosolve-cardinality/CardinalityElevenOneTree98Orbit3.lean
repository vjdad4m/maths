import CardinalityElevenOneTree98Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenOneOrbitOK98_3_0 : ∀ q∈elevenOneWires98_3_0, orbitChoiceFast elevenOneShape98 elevenOneFix98_3 204 q := by decide +kernel
private theorem elevenOneOrbitOK98_3_1 : ∀ q∈elevenOneWires98_3_1, orbitChoiceFast elevenOneShape98 elevenOneFix98_3 204 q := by decide +kernel
private theorem elevenOneOrbitOK98_3Suffix0 : ∀ q∈elevenOneWires98_3Suffix0, orbitChoiceFast elevenOneShape98 elevenOneFix98_3 204 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenOneShape98 elevenOneFix98_3 204 q) elevenOneWires98_3_0 elevenOneWires98_3_1 elevenOneOrbitOK98_3_0 elevenOneOrbitOK98_3_1

theorem elevenOneOrbitOK98_3 : ∀ q∈elevenOneWires98_3, orbitChoiceValid elevenOneShape98 elevenOneFix98_3 204 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenOneShape98 elevenOneFix98_3 204 q (by decide +kernel) (elevenOneOrbitOK98_3Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
