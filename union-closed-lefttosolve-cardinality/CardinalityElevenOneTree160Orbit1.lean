import CardinalityElevenOneTree160Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenOneOrbitOK160_1_0 : ∀ q∈elevenOneWires160_1_0, orbitChoiceFast elevenOneShape160 elevenOneFix160_1 98 q := by decide +kernel
private theorem elevenOneOrbitOK160_1_1 : ∀ q∈elevenOneWires160_1_1, orbitChoiceFast elevenOneShape160 elevenOneFix160_1 98 q := by decide +kernel
private theorem elevenOneOrbitOK160_1_2 : ∀ q∈elevenOneWires160_1_2, orbitChoiceFast elevenOneShape160 elevenOneFix160_1 98 q := by decide +kernel
private theorem elevenOneOrbitOK160_1_3 : ∀ q∈elevenOneWires160_1_3, orbitChoiceFast elevenOneShape160 elevenOneFix160_1 98 q := by decide +kernel
private theorem elevenOneOrbitOK160_1Suffix2 : ∀ q∈elevenOneWires160_1Suffix2, orbitChoiceFast elevenOneShape160 elevenOneFix160_1 98 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenOneShape160 elevenOneFix160_1 98 q) elevenOneWires160_1_2 elevenOneWires160_1_3 elevenOneOrbitOK160_1_2 elevenOneOrbitOK160_1_3
private theorem elevenOneOrbitOK160_1Suffix1 : ∀ q∈elevenOneWires160_1Suffix1, orbitChoiceFast elevenOneShape160 elevenOneFix160_1 98 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenOneShape160 elevenOneFix160_1 98 q) elevenOneWires160_1_1 elevenOneWires160_1Suffix2 elevenOneOrbitOK160_1_1 elevenOneOrbitOK160_1Suffix2
private theorem elevenOneOrbitOK160_1Suffix0 : ∀ q∈elevenOneWires160_1Suffix0, orbitChoiceFast elevenOneShape160 elevenOneFix160_1 98 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenOneShape160 elevenOneFix160_1 98 q) elevenOneWires160_1_0 elevenOneWires160_1Suffix1 elevenOneOrbitOK160_1_0 elevenOneOrbitOK160_1Suffix1

theorem elevenOneOrbitOK160_1 : ∀ q∈elevenOneWires160_1, orbitChoiceValid elevenOneShape160 elevenOneFix160_1 98 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenOneShape160 elevenOneFix160_1 98 q (by decide +kernel) (elevenOneOrbitOK160_1Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
