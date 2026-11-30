import CardinalityElevenOneTree209Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenOneOrbitOK209_1_0 : ∀ q∈elevenOneWires209_1_0, orbitChoiceFast elevenOneShape209 elevenOneFix209_1 14 q := by decide +kernel
private theorem elevenOneOrbitOK209_1_1 : ∀ q∈elevenOneWires209_1_1, orbitChoiceFast elevenOneShape209 elevenOneFix209_1 14 q := by decide +kernel
private theorem elevenOneOrbitOK209_1_2 : ∀ q∈elevenOneWires209_1_2, orbitChoiceFast elevenOneShape209 elevenOneFix209_1 14 q := by decide +kernel
private theorem elevenOneOrbitOK209_1Suffix1 : ∀ q∈elevenOneWires209_1Suffix1, orbitChoiceFast elevenOneShape209 elevenOneFix209_1 14 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenOneShape209 elevenOneFix209_1 14 q) elevenOneWires209_1_1 elevenOneWires209_1_2 elevenOneOrbitOK209_1_1 elevenOneOrbitOK209_1_2
private theorem elevenOneOrbitOK209_1Suffix0 : ∀ q∈elevenOneWires209_1Suffix0, orbitChoiceFast elevenOneShape209 elevenOneFix209_1 14 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenOneShape209 elevenOneFix209_1 14 q) elevenOneWires209_1_0 elevenOneWires209_1Suffix1 elevenOneOrbitOK209_1_0 elevenOneOrbitOK209_1Suffix1

theorem elevenOneOrbitOK209_1 : ∀ q∈elevenOneWires209_1, orbitChoiceValid elevenOneShape209 elevenOneFix209_1 14 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenOneShape209 elevenOneFix209_1 14 q (by decide +kernel) (elevenOneOrbitOK209_1Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
