import CardinalityElevenOneTree183Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenOneOrbitOK183_1_0 : ∀ q∈elevenOneWires183_1_0, orbitChoiceFast elevenOneShape183 elevenOneFix183_1 194 q := by decide +kernel
private theorem elevenOneOrbitOK183_1_1 : ∀ q∈elevenOneWires183_1_1, orbitChoiceFast elevenOneShape183 elevenOneFix183_1 194 q := by decide +kernel
private theorem elevenOneOrbitOK183_1_2 : ∀ q∈elevenOneWires183_1_2, orbitChoiceFast elevenOneShape183 elevenOneFix183_1 194 q := by decide +kernel
private theorem elevenOneOrbitOK183_1_3 : ∀ q∈elevenOneWires183_1_3, orbitChoiceFast elevenOneShape183 elevenOneFix183_1 194 q := by decide +kernel
private theorem elevenOneOrbitOK183_1Suffix2 : ∀ q∈elevenOneWires183_1Suffix2, orbitChoiceFast elevenOneShape183 elevenOneFix183_1 194 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenOneShape183 elevenOneFix183_1 194 q) elevenOneWires183_1_2 elevenOneWires183_1_3 elevenOneOrbitOK183_1_2 elevenOneOrbitOK183_1_3
private theorem elevenOneOrbitOK183_1Suffix1 : ∀ q∈elevenOneWires183_1Suffix1, orbitChoiceFast elevenOneShape183 elevenOneFix183_1 194 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenOneShape183 elevenOneFix183_1 194 q) elevenOneWires183_1_1 elevenOneWires183_1Suffix2 elevenOneOrbitOK183_1_1 elevenOneOrbitOK183_1Suffix2
private theorem elevenOneOrbitOK183_1Suffix0 : ∀ q∈elevenOneWires183_1Suffix0, orbitChoiceFast elevenOneShape183 elevenOneFix183_1 194 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenOneShape183 elevenOneFix183_1 194 q) elevenOneWires183_1_0 elevenOneWires183_1Suffix1 elevenOneOrbitOK183_1_0 elevenOneOrbitOK183_1Suffix1

theorem elevenOneOrbitOK183_1 : ∀ q∈elevenOneWires183_1, orbitChoiceValid elevenOneShape183 elevenOneFix183_1 194 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenOneShape183 elevenOneFix183_1 194 q (by decide +kernel) (elevenOneOrbitOK183_1Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
