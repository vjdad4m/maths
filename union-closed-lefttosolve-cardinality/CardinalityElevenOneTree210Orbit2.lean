import CardinalityElevenOneTree210Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenOneOrbitOK210_2_0 : ∀ q∈elevenOneWires210_2_0, orbitChoiceFast elevenOneShape210 elevenOneFix210_2 14 q := by decide +kernel
private theorem elevenOneOrbitOK210_2_1 : ∀ q∈elevenOneWires210_2_1, orbitChoiceFast elevenOneShape210 elevenOneFix210_2 14 q := by decide +kernel
private theorem elevenOneOrbitOK210_2_2 : ∀ q∈elevenOneWires210_2_2, orbitChoiceFast elevenOneShape210 elevenOneFix210_2 14 q := by decide +kernel
private theorem elevenOneOrbitOK210_2Suffix1 : ∀ q∈elevenOneWires210_2Suffix1, orbitChoiceFast elevenOneShape210 elevenOneFix210_2 14 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenOneShape210 elevenOneFix210_2 14 q) elevenOneWires210_2_1 elevenOneWires210_2_2 elevenOneOrbitOK210_2_1 elevenOneOrbitOK210_2_2
private theorem elevenOneOrbitOK210_2Suffix0 : ∀ q∈elevenOneWires210_2Suffix0, orbitChoiceFast elevenOneShape210 elevenOneFix210_2 14 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenOneShape210 elevenOneFix210_2 14 q) elevenOneWires210_2_0 elevenOneWires210_2Suffix1 elevenOneOrbitOK210_2_0 elevenOneOrbitOK210_2Suffix1

theorem elevenOneOrbitOK210_2 : ∀ q∈elevenOneWires210_2, orbitChoiceValid elevenOneShape210 elevenOneFix210_2 14 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenOneShape210 elevenOneFix210_2 14 q (by decide +kernel) (elevenOneOrbitOK210_2Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
