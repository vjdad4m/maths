import CardinalityElevenOneTree160Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenOneOrbitOK160_2_0 : ∀ q∈elevenOneWires160_2_0, orbitChoiceFast elevenOneShape160 elevenOneFix160_2 224 q := by decide +kernel
private theorem elevenOneOrbitOK160_2_1 : ∀ q∈elevenOneWires160_2_1, orbitChoiceFast elevenOneShape160 elevenOneFix160_2 224 q := by decide +kernel
private theorem elevenOneOrbitOK160_2_2 : ∀ q∈elevenOneWires160_2_2, orbitChoiceFast elevenOneShape160 elevenOneFix160_2 224 q := by decide +kernel
private theorem elevenOneOrbitOK160_2Suffix1 : ∀ q∈elevenOneWires160_2Suffix1, orbitChoiceFast elevenOneShape160 elevenOneFix160_2 224 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenOneShape160 elevenOneFix160_2 224 q) elevenOneWires160_2_1 elevenOneWires160_2_2 elevenOneOrbitOK160_2_1 elevenOneOrbitOK160_2_2
private theorem elevenOneOrbitOK160_2Suffix0 : ∀ q∈elevenOneWires160_2Suffix0, orbitChoiceFast elevenOneShape160 elevenOneFix160_2 224 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenOneShape160 elevenOneFix160_2 224 q) elevenOneWires160_2_0 elevenOneWires160_2Suffix1 elevenOneOrbitOK160_2_0 elevenOneOrbitOK160_2Suffix1

theorem elevenOneOrbitOK160_2 : ∀ q∈elevenOneWires160_2, orbitChoiceValid elevenOneShape160 elevenOneFix160_2 224 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenOneShape160 elevenOneFix160_2 224 q (by decide +kernel) (elevenOneOrbitOK160_2Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
