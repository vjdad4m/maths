import CardinalityElevenOneTree204Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenOneOrbitOK204_1_0 : ∀ q∈elevenOneWires204_1_0, orbitChoiceFast elevenOneShape204 elevenOneFix204_1 14 q := by decide +kernel
private theorem elevenOneOrbitOK204_1_1 : ∀ q∈elevenOneWires204_1_1, orbitChoiceFast elevenOneShape204 elevenOneFix204_1 14 q := by decide +kernel
private theorem elevenOneOrbitOK204_1Suffix0 : ∀ q∈elevenOneWires204_1Suffix0, orbitChoiceFast elevenOneShape204 elevenOneFix204_1 14 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenOneShape204 elevenOneFix204_1 14 q) elevenOneWires204_1_0 elevenOneWires204_1_1 elevenOneOrbitOK204_1_0 elevenOneOrbitOK204_1_1

theorem elevenOneOrbitOK204_1 : ∀ q∈elevenOneWires204_1, orbitChoiceValid elevenOneShape204 elevenOneFix204_1 14 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenOneShape204 elevenOneFix204_1 14 q (by decide +kernel) (elevenOneOrbitOK204_1Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
