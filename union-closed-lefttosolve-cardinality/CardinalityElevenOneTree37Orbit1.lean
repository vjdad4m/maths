import CardinalityElevenOneTree37Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenOneOrbitOK37_1_0 : ∀ q∈elevenOneWires37_1_0, orbitChoiceFast elevenOneShape37 elevenOneFix37_1 448 q := by decide +kernel
private theorem elevenOneOrbitOK37_1_1 : ∀ q∈elevenOneWires37_1_1, orbitChoiceFast elevenOneShape37 elevenOneFix37_1 448 q := by decide +kernel
private theorem elevenOneOrbitOK37_1Suffix0 : ∀ q∈elevenOneWires37_1Suffix0, orbitChoiceFast elevenOneShape37 elevenOneFix37_1 448 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenOneShape37 elevenOneFix37_1 448 q) elevenOneWires37_1_0 elevenOneWires37_1_1 elevenOneOrbitOK37_1_0 elevenOneOrbitOK37_1_1

theorem elevenOneOrbitOK37_1 : ∀ q∈elevenOneWires37_1, orbitChoiceValid elevenOneShape37 elevenOneFix37_1 448 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenOneShape37 elevenOneFix37_1 448 q (by decide +kernel) (elevenOneOrbitOK37_1Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
