import CardinalityElevenOneTree183Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenOneOrbitOK183_3_0 : ∀ q∈elevenOneWires183_3_0, orbitChoiceFast elevenOneShape183 elevenOneFix183_3 198 q := by decide +kernel
private theorem elevenOneOrbitOK183_3_1 : ∀ q∈elevenOneWires183_3_1, orbitChoiceFast elevenOneShape183 elevenOneFix183_3 198 q := by decide +kernel
private theorem elevenOneOrbitOK183_3_2 : ∀ q∈elevenOneWires183_3_2, orbitChoiceFast elevenOneShape183 elevenOneFix183_3 198 q := by decide +kernel
private theorem elevenOneOrbitOK183_3_3 : ∀ q∈elevenOneWires183_3_3, orbitChoiceFast elevenOneShape183 elevenOneFix183_3 198 q := by decide +kernel
private theorem elevenOneOrbitOK183_3Suffix2 : ∀ q∈elevenOneWires183_3Suffix2, orbitChoiceFast elevenOneShape183 elevenOneFix183_3 198 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenOneShape183 elevenOneFix183_3 198 q) elevenOneWires183_3_2 elevenOneWires183_3_3 elevenOneOrbitOK183_3_2 elevenOneOrbitOK183_3_3
private theorem elevenOneOrbitOK183_3Suffix1 : ∀ q∈elevenOneWires183_3Suffix1, orbitChoiceFast elevenOneShape183 elevenOneFix183_3 198 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenOneShape183 elevenOneFix183_3 198 q) elevenOneWires183_3_1 elevenOneWires183_3Suffix2 elevenOneOrbitOK183_3_1 elevenOneOrbitOK183_3Suffix2
private theorem elevenOneOrbitOK183_3Suffix0 : ∀ q∈elevenOneWires183_3Suffix0, orbitChoiceFast elevenOneShape183 elevenOneFix183_3 198 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenOneShape183 elevenOneFix183_3 198 q) elevenOneWires183_3_0 elevenOneWires183_3Suffix1 elevenOneOrbitOK183_3_0 elevenOneOrbitOK183_3Suffix1

theorem elevenOneOrbitOK183_3 : ∀ q∈elevenOneWires183_3, orbitChoiceValid elevenOneShape183 elevenOneFix183_3 198 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenOneShape183 elevenOneFix183_3 198 q (by decide +kernel) (elevenOneOrbitOK183_3Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
