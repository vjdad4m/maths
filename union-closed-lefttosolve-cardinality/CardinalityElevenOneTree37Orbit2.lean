import CardinalityElevenOneTree37Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenOneOrbitOK37_2_0 : ∀ q∈elevenOneWires37_2_0, orbitChoiceFast elevenOneShape37 elevenOneFix37_2 200 q := by decide +kernel
private theorem elevenOneOrbitOK37_2_1 : ∀ q∈elevenOneWires37_2_1, orbitChoiceFast elevenOneShape37 elevenOneFix37_2 200 q := by decide +kernel
private theorem elevenOneOrbitOK37_2Suffix0 : ∀ q∈elevenOneWires37_2Suffix0, orbitChoiceFast elevenOneShape37 elevenOneFix37_2 200 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenOneShape37 elevenOneFix37_2 200 q) elevenOneWires37_2_0 elevenOneWires37_2_1 elevenOneOrbitOK37_2_0 elevenOneOrbitOK37_2_1

theorem elevenOneOrbitOK37_2 : ∀ q∈elevenOneWires37_2, orbitChoiceValid elevenOneShape37 elevenOneFix37_2 200 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenOneShape37 elevenOneFix37_2 200 q (by decide +kernel) (elevenOneOrbitOK37_2Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
