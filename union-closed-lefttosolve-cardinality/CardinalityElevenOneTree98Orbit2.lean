import CardinalityElevenOneTree98Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenOneOrbitOK98_2_0 : ∀ q∈elevenOneWires98_2_0, orbitChoiceFast elevenOneShape98 elevenOneFix98_2 194 q := by decide +kernel
private theorem elevenOneOrbitOK98_2_1 : ∀ q∈elevenOneWires98_2_1, orbitChoiceFast elevenOneShape98 elevenOneFix98_2 194 q := by decide +kernel
private theorem elevenOneOrbitOK98_2Suffix0 : ∀ q∈elevenOneWires98_2Suffix0, orbitChoiceFast elevenOneShape98 elevenOneFix98_2 194 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenOneShape98 elevenOneFix98_2 194 q) elevenOneWires98_2_0 elevenOneWires98_2_1 elevenOneOrbitOK98_2_0 elevenOneOrbitOK98_2_1

theorem elevenOneOrbitOK98_2 : ∀ q∈elevenOneWires98_2, orbitChoiceValid elevenOneShape98 elevenOneFix98_2 194 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenOneShape98 elevenOneFix98_2 194 q (by decide +kernel) (elevenOneOrbitOK98_2Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
