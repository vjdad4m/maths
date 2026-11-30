import CardinalityElevenOneTree211Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenOneOrbitOK211_1_0 : ∀ q∈elevenOneWires211_1_0, orbitChoiceFast elevenOneShape211 elevenOneFix211_1 14 q := by decide +kernel
private theorem elevenOneOrbitOK211_1_1 : ∀ q∈elevenOneWires211_1_1, orbitChoiceFast elevenOneShape211 elevenOneFix211_1 14 q := by decide +kernel
private theorem elevenOneOrbitOK211_1_2 : ∀ q∈elevenOneWires211_1_2, orbitChoiceFast elevenOneShape211 elevenOneFix211_1 14 q := by decide +kernel
private theorem elevenOneOrbitOK211_1Suffix1 : ∀ q∈elevenOneWires211_1Suffix1, orbitChoiceFast elevenOneShape211 elevenOneFix211_1 14 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenOneShape211 elevenOneFix211_1 14 q) elevenOneWires211_1_1 elevenOneWires211_1_2 elevenOneOrbitOK211_1_1 elevenOneOrbitOK211_1_2
private theorem elevenOneOrbitOK211_1Suffix0 : ∀ q∈elevenOneWires211_1Suffix0, orbitChoiceFast elevenOneShape211 elevenOneFix211_1 14 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenOneShape211 elevenOneFix211_1 14 q) elevenOneWires211_1_0 elevenOneWires211_1Suffix1 elevenOneOrbitOK211_1_0 elevenOneOrbitOK211_1Suffix1

theorem elevenOneOrbitOK211_1 : ∀ q∈elevenOneWires211_1, orbitChoiceValid elevenOneShape211 elevenOneFix211_1 14 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenOneShape211 elevenOneFix211_1 14 q (by decide +kernel) (elevenOneOrbitOK211_1Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
