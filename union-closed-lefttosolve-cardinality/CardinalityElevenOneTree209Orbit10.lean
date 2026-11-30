import CardinalityElevenOneTree209Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenOneOrbitOK209_10_0 : ∀ q∈elevenOneWires209_10_0, orbitChoiceFast elevenOneShape209 elevenOneFix209_10 402 q := by decide +kernel
private theorem elevenOneOrbitOK209_10_1 : ∀ q∈elevenOneWires209_10_1, orbitChoiceFast elevenOneShape209 elevenOneFix209_10 402 q := by decide +kernel
private theorem elevenOneOrbitOK209_10Suffix0 : ∀ q∈elevenOneWires209_10Suffix0, orbitChoiceFast elevenOneShape209 elevenOneFix209_10 402 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenOneShape209 elevenOneFix209_10 402 q) elevenOneWires209_10_0 elevenOneWires209_10_1 elevenOneOrbitOK209_10_0 elevenOneOrbitOK209_10_1

theorem elevenOneOrbitOK209_10 : ∀ q∈elevenOneWires209_10, orbitChoiceValid elevenOneShape209 elevenOneFix209_10 402 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenOneShape209 elevenOneFix209_10 402 q (by decide +kernel) (elevenOneOrbitOK209_10Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
