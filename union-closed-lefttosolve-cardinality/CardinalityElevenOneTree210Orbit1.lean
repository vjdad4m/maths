import CardinalityElevenOneTree210Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenOneOrbitOK210_1_0 : ∀ q∈elevenOneWires210_1_0, orbitChoiceFast elevenOneShape210 elevenOneFix210_1 518 q := by decide +kernel
private theorem elevenOneOrbitOK210_1_1 : ∀ q∈elevenOneWires210_1_1, orbitChoiceFast elevenOneShape210 elevenOneFix210_1 518 q := by decide +kernel
private theorem elevenOneOrbitOK210_1_2 : ∀ q∈elevenOneWires210_1_2, orbitChoiceFast elevenOneShape210 elevenOneFix210_1 518 q := by decide +kernel
private theorem elevenOneOrbitOK210_1_3 : ∀ q∈elevenOneWires210_1_3, orbitChoiceFast elevenOneShape210 elevenOneFix210_1 518 q := by decide +kernel
private theorem elevenOneOrbitOK210_1Suffix2 : ∀ q∈elevenOneWires210_1Suffix2, orbitChoiceFast elevenOneShape210 elevenOneFix210_1 518 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenOneShape210 elevenOneFix210_1 518 q) elevenOneWires210_1_2 elevenOneWires210_1_3 elevenOneOrbitOK210_1_2 elevenOneOrbitOK210_1_3
private theorem elevenOneOrbitOK210_1Suffix1 : ∀ q∈elevenOneWires210_1Suffix1, orbitChoiceFast elevenOneShape210 elevenOneFix210_1 518 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenOneShape210 elevenOneFix210_1 518 q) elevenOneWires210_1_1 elevenOneWires210_1Suffix2 elevenOneOrbitOK210_1_1 elevenOneOrbitOK210_1Suffix2
private theorem elevenOneOrbitOK210_1Suffix0 : ∀ q∈elevenOneWires210_1Suffix0, orbitChoiceFast elevenOneShape210 elevenOneFix210_1 518 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenOneShape210 elevenOneFix210_1 518 q) elevenOneWires210_1_0 elevenOneWires210_1Suffix1 elevenOneOrbitOK210_1_0 elevenOneOrbitOK210_1Suffix1

theorem elevenOneOrbitOK210_1 : ∀ q∈elevenOneWires210_1, orbitChoiceValid elevenOneShape210 elevenOneFix210_1 518 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenOneShape210 elevenOneFix210_1 518 q (by decide +kernel) (elevenOneOrbitOK210_1Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
