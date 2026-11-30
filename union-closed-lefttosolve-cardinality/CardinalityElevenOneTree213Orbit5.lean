import CardinalityElevenOneTree213Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenOneOrbitOK213_5_0 : ∀ q∈elevenOneWires213_5_0, orbitChoiceFast elevenOneShape213 elevenOneFix213_5 50 q := by decide +kernel
private theorem elevenOneOrbitOK213_5_1 : ∀ q∈elevenOneWires213_5_1, orbitChoiceFast elevenOneShape213 elevenOneFix213_5 50 q := by decide +kernel
private theorem elevenOneOrbitOK213_5_2 : ∀ q∈elevenOneWires213_5_2, orbitChoiceFast elevenOneShape213 elevenOneFix213_5 50 q := by decide +kernel
private theorem elevenOneOrbitOK213_5Suffix1 : ∀ q∈elevenOneWires213_5Suffix1, orbitChoiceFast elevenOneShape213 elevenOneFix213_5 50 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenOneShape213 elevenOneFix213_5 50 q) elevenOneWires213_5_1 elevenOneWires213_5_2 elevenOneOrbitOK213_5_1 elevenOneOrbitOK213_5_2
private theorem elevenOneOrbitOK213_5Suffix0 : ∀ q∈elevenOneWires213_5Suffix0, orbitChoiceFast elevenOneShape213 elevenOneFix213_5 50 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenOneShape213 elevenOneFix213_5 50 q) elevenOneWires213_5_0 elevenOneWires213_5Suffix1 elevenOneOrbitOK213_5_0 elevenOneOrbitOK213_5Suffix1

theorem elevenOneOrbitOK213_5 : ∀ q∈elevenOneWires213_5, orbitChoiceValid elevenOneShape213 elevenOneFix213_5 50 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenOneShape213 elevenOneFix213_5 50 q (by decide +kernel) (elevenOneOrbitOK213_5Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
