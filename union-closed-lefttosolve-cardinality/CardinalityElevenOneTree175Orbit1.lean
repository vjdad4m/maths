import CardinalityElevenOneTree175Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenOneOrbitOK175_1_0 : ∀ q∈elevenOneWires175_1_0, orbitChoiceFast elevenOneShape175 elevenOneFix175_1 770 q := by decide +kernel
private theorem elevenOneOrbitOK175_1_1 : ∀ q∈elevenOneWires175_1_1, orbitChoiceFast elevenOneShape175 elevenOneFix175_1 770 q := by decide +kernel
private theorem elevenOneOrbitOK175_1Suffix0 : ∀ q∈elevenOneWires175_1Suffix0, orbitChoiceFast elevenOneShape175 elevenOneFix175_1 770 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenOneShape175 elevenOneFix175_1 770 q) elevenOneWires175_1_0 elevenOneWires175_1_1 elevenOneOrbitOK175_1_0 elevenOneOrbitOK175_1_1

theorem elevenOneOrbitOK175_1 : ∀ q∈elevenOneWires175_1, orbitChoiceValid elevenOneShape175 elevenOneFix175_1 770 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenOneShape175 elevenOneFix175_1 770 q (by decide +kernel) (elevenOneOrbitOK175_1Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
