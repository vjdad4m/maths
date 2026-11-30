import CardinalityElevenOneTree160Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenOneOrbitOK160_3_0 : ∀ q∈elevenOneWires160_3_0, orbitChoiceFast elevenOneShape160 elevenOneFix160_3 226 q := by decide +kernel
private theorem elevenOneOrbitOK160_3_1 : ∀ q∈elevenOneWires160_3_1, orbitChoiceFast elevenOneShape160 elevenOneFix160_3 226 q := by decide +kernel
private theorem elevenOneOrbitOK160_3_2 : ∀ q∈elevenOneWires160_3_2, orbitChoiceFast elevenOneShape160 elevenOneFix160_3 226 q := by decide +kernel
private theorem elevenOneOrbitOK160_3_3 : ∀ q∈elevenOneWires160_3_3, orbitChoiceFast elevenOneShape160 elevenOneFix160_3 226 q := by decide +kernel
private theorem elevenOneOrbitOK160_3_4 : ∀ q∈elevenOneWires160_3_4, orbitChoiceFast elevenOneShape160 elevenOneFix160_3 226 q := by decide +kernel
private theorem elevenOneOrbitOK160_3Suffix3 : ∀ q∈elevenOneWires160_3Suffix3, orbitChoiceFast elevenOneShape160 elevenOneFix160_3 226 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenOneShape160 elevenOneFix160_3 226 q) elevenOneWires160_3_3 elevenOneWires160_3_4 elevenOneOrbitOK160_3_3 elevenOneOrbitOK160_3_4
private theorem elevenOneOrbitOK160_3Suffix2 : ∀ q∈elevenOneWires160_3Suffix2, orbitChoiceFast elevenOneShape160 elevenOneFix160_3 226 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenOneShape160 elevenOneFix160_3 226 q) elevenOneWires160_3_2 elevenOneWires160_3Suffix3 elevenOneOrbitOK160_3_2 elevenOneOrbitOK160_3Suffix3
private theorem elevenOneOrbitOK160_3Suffix1 : ∀ q∈elevenOneWires160_3Suffix1, orbitChoiceFast elevenOneShape160 elevenOneFix160_3 226 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenOneShape160 elevenOneFix160_3 226 q) elevenOneWires160_3_1 elevenOneWires160_3Suffix2 elevenOneOrbitOK160_3_1 elevenOneOrbitOK160_3Suffix2
private theorem elevenOneOrbitOK160_3Suffix0 : ∀ q∈elevenOneWires160_3Suffix0, orbitChoiceFast elevenOneShape160 elevenOneFix160_3 226 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenOneShape160 elevenOneFix160_3 226 q) elevenOneWires160_3_0 elevenOneWires160_3Suffix1 elevenOneOrbitOK160_3_0 elevenOneOrbitOK160_3Suffix1

theorem elevenOneOrbitOK160_3 : ∀ q∈elevenOneWires160_3, orbitChoiceValid elevenOneShape160 elevenOneFix160_3 226 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenOneShape160 elevenOneFix160_3 226 q (by decide +kernel) (elevenOneOrbitOK160_3Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
