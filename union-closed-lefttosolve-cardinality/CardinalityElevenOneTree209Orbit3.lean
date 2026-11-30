import CardinalityElevenOneTree209Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenOneOrbitOK209_3_0 : ∀ q∈elevenOneWires209_3_0, orbitChoiceFast elevenOneShape209 elevenOneFix209_3 1550 q := by decide +kernel
private theorem elevenOneOrbitOK209_3_1 : ∀ q∈elevenOneWires209_3_1, orbitChoiceFast elevenOneShape209 elevenOneFix209_3 1550 q := by decide +kernel
private theorem elevenOneOrbitOK209_3_2 : ∀ q∈elevenOneWires209_3_2, orbitChoiceFast elevenOneShape209 elevenOneFix209_3 1550 q := by decide +kernel
private theorem elevenOneOrbitOK209_3Suffix1 : ∀ q∈elevenOneWires209_3Suffix1, orbitChoiceFast elevenOneShape209 elevenOneFix209_3 1550 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenOneShape209 elevenOneFix209_3 1550 q) elevenOneWires209_3_1 elevenOneWires209_3_2 elevenOneOrbitOK209_3_1 elevenOneOrbitOK209_3_2
private theorem elevenOneOrbitOK209_3Suffix0 : ∀ q∈elevenOneWires209_3Suffix0, orbitChoiceFast elevenOneShape209 elevenOneFix209_3 1550 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenOneShape209 elevenOneFix209_3 1550 q) elevenOneWires209_3_0 elevenOneWires209_3Suffix1 elevenOneOrbitOK209_3_0 elevenOneOrbitOK209_3Suffix1

theorem elevenOneOrbitOK209_3 : ∀ q∈elevenOneWires209_3, orbitChoiceValid elevenOneShape209 elevenOneFix209_3 1550 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenOneShape209 elevenOneFix209_3 1550 q (by decide +kernel) (elevenOneOrbitOK209_3Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
