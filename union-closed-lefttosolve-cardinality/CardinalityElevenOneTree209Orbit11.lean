import CardinalityElevenOneTree209Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenOneOrbitOK209_11_0 : ∀ q∈elevenOneWires209_11_0, orbitChoiceFast elevenOneShape209 elevenOneFix209_11 50 q := by decide +kernel
private theorem elevenOneOrbitOK209_11_1 : ∀ q∈elevenOneWires209_11_1, orbitChoiceFast elevenOneShape209 elevenOneFix209_11 50 q := by decide +kernel
private theorem elevenOneOrbitOK209_11Suffix0 : ∀ q∈elevenOneWires209_11Suffix0, orbitChoiceFast elevenOneShape209 elevenOneFix209_11 50 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenOneShape209 elevenOneFix209_11 50 q) elevenOneWires209_11_0 elevenOneWires209_11_1 elevenOneOrbitOK209_11_0 elevenOneOrbitOK209_11_1

theorem elevenOneOrbitOK209_11 : ∀ q∈elevenOneWires209_11, orbitChoiceValid elevenOneShape209 elevenOneFix209_11 50 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenOneShape209 elevenOneFix209_11 50 q (by decide +kernel) (elevenOneOrbitOK209_11Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
