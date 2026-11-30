import CardinalityElevenOneTree197Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenOneOrbitOK197_3_0 : ∀ q∈elevenOneWires197_3_0, orbitChoiceFast elevenOneShape197 elevenOneFix197_3 390 q := by decide +kernel
private theorem elevenOneOrbitOK197_3_1 : ∀ q∈elevenOneWires197_3_1, orbitChoiceFast elevenOneShape197 elevenOneFix197_3 390 q := by decide +kernel
private theorem elevenOneOrbitOK197_3_2 : ∀ q∈elevenOneWires197_3_2, orbitChoiceFast elevenOneShape197 elevenOneFix197_3 390 q := by decide +kernel
private theorem elevenOneOrbitOK197_3_3 : ∀ q∈elevenOneWires197_3_3, orbitChoiceFast elevenOneShape197 elevenOneFix197_3 390 q := by decide +kernel
private theorem elevenOneOrbitOK197_3_4 : ∀ q∈elevenOneWires197_3_4, orbitChoiceFast elevenOneShape197 elevenOneFix197_3 390 q := by decide +kernel
private theorem elevenOneOrbitOK197_3Suffix3 : ∀ q∈elevenOneWires197_3Suffix3, orbitChoiceFast elevenOneShape197 elevenOneFix197_3 390 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenOneShape197 elevenOneFix197_3 390 q) elevenOneWires197_3_3 elevenOneWires197_3_4 elevenOneOrbitOK197_3_3 elevenOneOrbitOK197_3_4
private theorem elevenOneOrbitOK197_3Suffix2 : ∀ q∈elevenOneWires197_3Suffix2, orbitChoiceFast elevenOneShape197 elevenOneFix197_3 390 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenOneShape197 elevenOneFix197_3 390 q) elevenOneWires197_3_2 elevenOneWires197_3Suffix3 elevenOneOrbitOK197_3_2 elevenOneOrbitOK197_3Suffix3
private theorem elevenOneOrbitOK197_3Suffix1 : ∀ q∈elevenOneWires197_3Suffix1, orbitChoiceFast elevenOneShape197 elevenOneFix197_3 390 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenOneShape197 elevenOneFix197_3 390 q) elevenOneWires197_3_1 elevenOneWires197_3Suffix2 elevenOneOrbitOK197_3_1 elevenOneOrbitOK197_3Suffix2
private theorem elevenOneOrbitOK197_3Suffix0 : ∀ q∈elevenOneWires197_3Suffix0, orbitChoiceFast elevenOneShape197 elevenOneFix197_3 390 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenOneShape197 elevenOneFix197_3 390 q) elevenOneWires197_3_0 elevenOneWires197_3Suffix1 elevenOneOrbitOK197_3_0 elevenOneOrbitOK197_3Suffix1

theorem elevenOneOrbitOK197_3 : ∀ q∈elevenOneWires197_3, orbitChoiceValid elevenOneShape197 elevenOneFix197_3 390 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenOneShape197 elevenOneFix197_3 390 q (by decide +kernel) (elevenOneOrbitOK197_3Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
