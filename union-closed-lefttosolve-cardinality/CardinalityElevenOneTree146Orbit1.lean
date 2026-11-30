import CardinalityElevenOneTree146Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenOneOrbitOK146_1_0 : ∀ q∈elevenOneWires146_1_0, orbitChoiceFast elevenOneShape146 elevenOneFix146_1 386 q := by decide +kernel
private theorem elevenOneOrbitOK146_1_1 : ∀ q∈elevenOneWires146_1_1, orbitChoiceFast elevenOneShape146 elevenOneFix146_1 386 q := by decide +kernel
private theorem elevenOneOrbitOK146_1Suffix0 : ∀ q∈elevenOneWires146_1Suffix0, orbitChoiceFast elevenOneShape146 elevenOneFix146_1 386 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenOneShape146 elevenOneFix146_1 386 q) elevenOneWires146_1_0 elevenOneWires146_1_1 elevenOneOrbitOK146_1_0 elevenOneOrbitOK146_1_1

theorem elevenOneOrbitOK146_1 : ∀ q∈elevenOneWires146_1, orbitChoiceValid elevenOneShape146 elevenOneFix146_1 386 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenOneShape146 elevenOneFix146_1 386 q (by decide +kernel) (elevenOneOrbitOK146_1Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
