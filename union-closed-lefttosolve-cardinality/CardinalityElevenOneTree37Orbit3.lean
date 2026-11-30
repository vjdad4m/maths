import CardinalityElevenOneTree37Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenOneOrbitOK37_3_0 : ∀ q∈elevenOneWires37_3_0, orbitChoiceFast elevenOneShape37 elevenOneFix37_3 193 q := by decide +kernel
private theorem elevenOneOrbitOK37_3_1 : ∀ q∈elevenOneWires37_3_1, orbitChoiceFast elevenOneShape37 elevenOneFix37_3 193 q := by decide +kernel
private theorem elevenOneOrbitOK37_3Suffix0 : ∀ q∈elevenOneWires37_3Suffix0, orbitChoiceFast elevenOneShape37 elevenOneFix37_3 193 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenOneShape37 elevenOneFix37_3 193 q) elevenOneWires37_3_0 elevenOneWires37_3_1 elevenOneOrbitOK37_3_0 elevenOneOrbitOK37_3_1

theorem elevenOneOrbitOK37_3 : ∀ q∈elevenOneWires37_3, orbitChoiceValid elevenOneShape37 elevenOneFix37_3 193 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenOneShape37 elevenOneFix37_3 193 q (by decide +kernel) (elevenOneOrbitOK37_3Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
