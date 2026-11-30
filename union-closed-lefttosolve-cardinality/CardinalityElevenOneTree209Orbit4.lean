import CardinalityElevenOneTree209Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenOneOrbitOK209_4_0 : ∀ q∈elevenOneWires209_4_0, orbitChoiceFast elevenOneShape209 elevenOneFix209_4 30 q := by decide +kernel
private theorem elevenOneOrbitOK209_4_1 : ∀ q∈elevenOneWires209_4_1, orbitChoiceFast elevenOneShape209 elevenOneFix209_4 30 q := by decide +kernel
private theorem elevenOneOrbitOK209_4Suffix0 : ∀ q∈elevenOneWires209_4Suffix0, orbitChoiceFast elevenOneShape209 elevenOneFix209_4 30 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenOneShape209 elevenOneFix209_4 30 q) elevenOneWires209_4_0 elevenOneWires209_4_1 elevenOneOrbitOK209_4_0 elevenOneOrbitOK209_4_1

theorem elevenOneOrbitOK209_4 : ∀ q∈elevenOneWires209_4, orbitChoiceValid elevenOneShape209 elevenOneFix209_4 30 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenOneShape209 elevenOneFix209_4 30 q (by decide +kernel) (elevenOneOrbitOK209_4Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
