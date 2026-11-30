import CardinalityElevenOneTree26Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenOneOrbitOK26_2_0 : ∀ q∈elevenOneWires26_2_0, orbitChoiceFast elevenOneShape26 elevenOneFix26_2 193 q := by decide +kernel
private theorem elevenOneOrbitOK26_2_1 : ∀ q∈elevenOneWires26_2_1, orbitChoiceFast elevenOneShape26 elevenOneFix26_2 193 q := by decide +kernel
private theorem elevenOneOrbitOK26_2Suffix0 : ∀ q∈elevenOneWires26_2Suffix0, orbitChoiceFast elevenOneShape26 elevenOneFix26_2 193 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenOneShape26 elevenOneFix26_2 193 q) elevenOneWires26_2_0 elevenOneWires26_2_1 elevenOneOrbitOK26_2_0 elevenOneOrbitOK26_2_1

theorem elevenOneOrbitOK26_2 : ∀ q∈elevenOneWires26_2, orbitChoiceValid elevenOneShape26 elevenOneFix26_2 193 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenOneShape26 elevenOneFix26_2 193 q (by decide +kernel) (elevenOneOrbitOK26_2Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
