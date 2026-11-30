import CardinalityElevenOneTree183Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenOneOrbitOK183_2_0 : ∀ q∈elevenOneWires183_2_0, orbitChoiceFast elevenOneShape183 elevenOneFix183_2 450 q := by decide +kernel
private theorem elevenOneOrbitOK183_2_1 : ∀ q∈elevenOneWires183_2_1, orbitChoiceFast elevenOneShape183 elevenOneFix183_2 450 q := by decide +kernel
private theorem elevenOneOrbitOK183_2_2 : ∀ q∈elevenOneWires183_2_2, orbitChoiceFast elevenOneShape183 elevenOneFix183_2 450 q := by decide +kernel
private theorem elevenOneOrbitOK183_2_3 : ∀ q∈elevenOneWires183_2_3, orbitChoiceFast elevenOneShape183 elevenOneFix183_2 450 q := by decide +kernel
private theorem elevenOneOrbitOK183_2Suffix2 : ∀ q∈elevenOneWires183_2Suffix2, orbitChoiceFast elevenOneShape183 elevenOneFix183_2 450 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenOneShape183 elevenOneFix183_2 450 q) elevenOneWires183_2_2 elevenOneWires183_2_3 elevenOneOrbitOK183_2_2 elevenOneOrbitOK183_2_3
private theorem elevenOneOrbitOK183_2Suffix1 : ∀ q∈elevenOneWires183_2Suffix1, orbitChoiceFast elevenOneShape183 elevenOneFix183_2 450 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenOneShape183 elevenOneFix183_2 450 q) elevenOneWires183_2_1 elevenOneWires183_2Suffix2 elevenOneOrbitOK183_2_1 elevenOneOrbitOK183_2Suffix2
private theorem elevenOneOrbitOK183_2Suffix0 : ∀ q∈elevenOneWires183_2Suffix0, orbitChoiceFast elevenOneShape183 elevenOneFix183_2 450 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenOneShape183 elevenOneFix183_2 450 q) elevenOneWires183_2_0 elevenOneWires183_2Suffix1 elevenOneOrbitOK183_2_0 elevenOneOrbitOK183_2Suffix1

theorem elevenOneOrbitOK183_2 : ∀ q∈elevenOneWires183_2, orbitChoiceValid elevenOneShape183 elevenOneFix183_2 450 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenOneShape183 elevenOneFix183_2 450 q (by decide +kernel) (elevenOneOrbitOK183_2Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
