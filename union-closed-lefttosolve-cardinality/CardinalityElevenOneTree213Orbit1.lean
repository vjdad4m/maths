import CardinalityElevenOneTree213Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenOneOrbitOK213_1_0 : ∀ q∈elevenOneWires213_1_0, orbitChoiceFast elevenOneShape213 elevenOneFix213_1 14 q := by decide +kernel
private theorem elevenOneOrbitOK213_1_1 : ∀ q∈elevenOneWires213_1_1, orbitChoiceFast elevenOneShape213 elevenOneFix213_1 14 q := by decide +kernel
private theorem elevenOneOrbitOK213_1_2 : ∀ q∈elevenOneWires213_1_2, orbitChoiceFast elevenOneShape213 elevenOneFix213_1 14 q := by decide +kernel
private theorem elevenOneOrbitOK213_1_3 : ∀ q∈elevenOneWires213_1_3, orbitChoiceFast elevenOneShape213 elevenOneFix213_1 14 q := by decide +kernel
private theorem elevenOneOrbitOK213_1_4 : ∀ q∈elevenOneWires213_1_4, orbitChoiceFast elevenOneShape213 elevenOneFix213_1 14 q := by decide +kernel
private theorem elevenOneOrbitOK213_1Suffix3 : ∀ q∈elevenOneWires213_1Suffix3, orbitChoiceFast elevenOneShape213 elevenOneFix213_1 14 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenOneShape213 elevenOneFix213_1 14 q) elevenOneWires213_1_3 elevenOneWires213_1_4 elevenOneOrbitOK213_1_3 elevenOneOrbitOK213_1_4
private theorem elevenOneOrbitOK213_1Suffix2 : ∀ q∈elevenOneWires213_1Suffix2, orbitChoiceFast elevenOneShape213 elevenOneFix213_1 14 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenOneShape213 elevenOneFix213_1 14 q) elevenOneWires213_1_2 elevenOneWires213_1Suffix3 elevenOneOrbitOK213_1_2 elevenOneOrbitOK213_1Suffix3
private theorem elevenOneOrbitOK213_1Suffix1 : ∀ q∈elevenOneWires213_1Suffix1, orbitChoiceFast elevenOneShape213 elevenOneFix213_1 14 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenOneShape213 elevenOneFix213_1 14 q) elevenOneWires213_1_1 elevenOneWires213_1Suffix2 elevenOneOrbitOK213_1_1 elevenOneOrbitOK213_1Suffix2
private theorem elevenOneOrbitOK213_1Suffix0 : ∀ q∈elevenOneWires213_1Suffix0, orbitChoiceFast elevenOneShape213 elevenOneFix213_1 14 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenOneShape213 elevenOneFix213_1 14 q) elevenOneWires213_1_0 elevenOneWires213_1Suffix1 elevenOneOrbitOK213_1_0 elevenOneOrbitOK213_1Suffix1

theorem elevenOneOrbitOK213_1 : ∀ q∈elevenOneWires213_1, orbitChoiceValid elevenOneShape213 elevenOneFix213_1 14 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenOneShape213 elevenOneFix213_1 14 q (by decide +kernel) (elevenOneOrbitOK213_1Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
