import CardinalityElevenOneTree197Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenOneOrbitOK197_1_0 : ∀ q∈elevenOneWires197_1_0, orbitChoiceFast elevenOneShape197 elevenOneFix197_1 386 q := by decide +kernel
private theorem elevenOneOrbitOK197_1_1 : ∀ q∈elevenOneWires197_1_1, orbitChoiceFast elevenOneShape197 elevenOneFix197_1 386 q := by decide +kernel
private theorem elevenOneOrbitOK197_1_2 : ∀ q∈elevenOneWires197_1_2, orbitChoiceFast elevenOneShape197 elevenOneFix197_1 386 q := by decide +kernel
private theorem elevenOneOrbitOK197_1Suffix1 : ∀ q∈elevenOneWires197_1Suffix1, orbitChoiceFast elevenOneShape197 elevenOneFix197_1 386 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenOneShape197 elevenOneFix197_1 386 q) elevenOneWires197_1_1 elevenOneWires197_1_2 elevenOneOrbitOK197_1_1 elevenOneOrbitOK197_1_2
private theorem elevenOneOrbitOK197_1Suffix0 : ∀ q∈elevenOneWires197_1Suffix0, orbitChoiceFast elevenOneShape197 elevenOneFix197_1 386 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenOneShape197 elevenOneFix197_1 386 q) elevenOneWires197_1_0 elevenOneWires197_1Suffix1 elevenOneOrbitOK197_1_0 elevenOneOrbitOK197_1Suffix1

theorem elevenOneOrbitOK197_1 : ∀ q∈elevenOneWires197_1, orbitChoiceValid elevenOneShape197 elevenOneFix197_1 386 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenOneShape197 elevenOneFix197_1 386 q (by decide +kernel) (elevenOneOrbitOK197_1Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
