import CardinalityElevenOneTree26Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenOneOrbitOK26_1_0 : ∀ q∈elevenOneWires26_1_0, orbitChoiceFast elevenOneShape26 elevenOneFix26_1 448 q := by decide +kernel
private theorem elevenOneOrbitOK26_1_1 : ∀ q∈elevenOneWires26_1_1, orbitChoiceFast elevenOneShape26 elevenOneFix26_1 448 q := by decide +kernel
private theorem elevenOneOrbitOK26_1Suffix0 : ∀ q∈elevenOneWires26_1Suffix0, orbitChoiceFast elevenOneShape26 elevenOneFix26_1 448 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenOneShape26 elevenOneFix26_1 448 q) elevenOneWires26_1_0 elevenOneWires26_1_1 elevenOneOrbitOK26_1_0 elevenOneOrbitOK26_1_1

theorem elevenOneOrbitOK26_1 : ∀ q∈elevenOneWires26_1, orbitChoiceValid elevenOneShape26 elevenOneFix26_1 448 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenOneShape26 elevenOneFix26_1 448 q (by decide +kernel) (elevenOneOrbitOK26_1Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
