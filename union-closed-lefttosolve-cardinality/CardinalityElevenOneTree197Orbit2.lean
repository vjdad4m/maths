import CardinalityElevenOneTree197Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenOneOrbitOK197_2_0 : ∀ q∈elevenOneWires197_2_0, orbitChoiceFast elevenOneShape197 elevenOneFix197_2 134 q := by decide +kernel
private theorem elevenOneOrbitOK197_2_1 : ∀ q∈elevenOneWires197_2_1, orbitChoiceFast elevenOneShape197 elevenOneFix197_2 134 q := by decide +kernel
private theorem elevenOneOrbitOK197_2_2 : ∀ q∈elevenOneWires197_2_2, orbitChoiceFast elevenOneShape197 elevenOneFix197_2 134 q := by decide +kernel
private theorem elevenOneOrbitOK197_2Suffix1 : ∀ q∈elevenOneWires197_2Suffix1, orbitChoiceFast elevenOneShape197 elevenOneFix197_2 134 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenOneShape197 elevenOneFix197_2 134 q) elevenOneWires197_2_1 elevenOneWires197_2_2 elevenOneOrbitOK197_2_1 elevenOneOrbitOK197_2_2
private theorem elevenOneOrbitOK197_2Suffix0 : ∀ q∈elevenOneWires197_2Suffix0, orbitChoiceFast elevenOneShape197 elevenOneFix197_2 134 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenOneShape197 elevenOneFix197_2 134 q) elevenOneWires197_2_0 elevenOneWires197_2Suffix1 elevenOneOrbitOK197_2_0 elevenOneOrbitOK197_2Suffix1

theorem elevenOneOrbitOK197_2 : ∀ q∈elevenOneWires197_2, orbitChoiceValid elevenOneShape197 elevenOneFix197_2 134 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenOneShape197 elevenOneFix197_2 134 q (by decide +kernel) (elevenOneOrbitOK197_2Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
