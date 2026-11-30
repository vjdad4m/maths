import CardinalityElevenOneTree204Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenOneOrbitOK204_2_0 : ∀ q∈elevenOneWires204_2_0, orbitChoiceFast elevenOneShape204 elevenOneFix204_2 198 q := by decide +kernel
private theorem elevenOneOrbitOK204_2_1 : ∀ q∈elevenOneWires204_2_1, orbitChoiceFast elevenOneShape204 elevenOneFix204_2 198 q := by decide +kernel
private theorem elevenOneOrbitOK204_2Suffix0 : ∀ q∈elevenOneWires204_2Suffix0, orbitChoiceFast elevenOneShape204 elevenOneFix204_2 198 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenOneShape204 elevenOneFix204_2 198 q) elevenOneWires204_2_0 elevenOneWires204_2_1 elevenOneOrbitOK204_2_0 elevenOneOrbitOK204_2_1

theorem elevenOneOrbitOK204_2 : ∀ q∈elevenOneWires204_2, orbitChoiceValid elevenOneShape204 elevenOneFix204_2 198 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenOneShape204 elevenOneFix204_2 198 q (by decide +kernel) (elevenOneOrbitOK204_2Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
