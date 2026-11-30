import CardinalityElevenOneTree98Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenOneOrbitOK98_1_0 : ∀ q∈elevenOneWires98_1_0, orbitChoiceFast elevenOneShape98 elevenOneFix98_1 448 q := by decide +kernel
private theorem elevenOneOrbitOK98_1_1 : ∀ q∈elevenOneWires98_1_1, orbitChoiceFast elevenOneShape98 elevenOneFix98_1 448 q := by decide +kernel
private theorem elevenOneOrbitOK98_1Suffix0 : ∀ q∈elevenOneWires98_1Suffix0, orbitChoiceFast elevenOneShape98 elevenOneFix98_1 448 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenOneShape98 elevenOneFix98_1 448 q) elevenOneWires98_1_0 elevenOneWires98_1_1 elevenOneOrbitOK98_1_0 elevenOneOrbitOK98_1_1

theorem elevenOneOrbitOK98_1 : ∀ q∈elevenOneWires98_1, orbitChoiceValid elevenOneShape98 elevenOneFix98_1 448 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenOneShape98 elevenOneFix98_1 448 q (by decide +kernel) (elevenOneOrbitOK98_1Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
