import CardinalityElevenOneTree210Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenOneOrbitOK210_3_0 : ∀ q∈elevenOneWires210_3_0, orbitChoiceFast elevenOneShape210 elevenOneFix210_3 526 q := by decide +kernel
private theorem elevenOneOrbitOK210_3_1 : ∀ q∈elevenOneWires210_3_1, orbitChoiceFast elevenOneShape210 elevenOneFix210_3 526 q := by decide +kernel
private theorem elevenOneOrbitOK210_3_2 : ∀ q∈elevenOneWires210_3_2, orbitChoiceFast elevenOneShape210 elevenOneFix210_3 526 q := by decide +kernel
private theorem elevenOneOrbitOK210_3_3 : ∀ q∈elevenOneWires210_3_3, orbitChoiceFast elevenOneShape210 elevenOneFix210_3 526 q := by decide +kernel
private theorem elevenOneOrbitOK210_3_4 : ∀ q∈elevenOneWires210_3_4, orbitChoiceFast elevenOneShape210 elevenOneFix210_3 526 q := by decide +kernel
private theorem elevenOneOrbitOK210_3Suffix3 : ∀ q∈elevenOneWires210_3Suffix3, orbitChoiceFast elevenOneShape210 elevenOneFix210_3 526 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenOneShape210 elevenOneFix210_3 526 q) elevenOneWires210_3_3 elevenOneWires210_3_4 elevenOneOrbitOK210_3_3 elevenOneOrbitOK210_3_4
private theorem elevenOneOrbitOK210_3Suffix2 : ∀ q∈elevenOneWires210_3Suffix2, orbitChoiceFast elevenOneShape210 elevenOneFix210_3 526 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenOneShape210 elevenOneFix210_3 526 q) elevenOneWires210_3_2 elevenOneWires210_3Suffix3 elevenOneOrbitOK210_3_2 elevenOneOrbitOK210_3Suffix3
private theorem elevenOneOrbitOK210_3Suffix1 : ∀ q∈elevenOneWires210_3Suffix1, orbitChoiceFast elevenOneShape210 elevenOneFix210_3 526 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenOneShape210 elevenOneFix210_3 526 q) elevenOneWires210_3_1 elevenOneWires210_3Suffix2 elevenOneOrbitOK210_3_1 elevenOneOrbitOK210_3Suffix2
private theorem elevenOneOrbitOK210_3Suffix0 : ∀ q∈elevenOneWires210_3Suffix0, orbitChoiceFast elevenOneShape210 elevenOneFix210_3 526 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenOneShape210 elevenOneFix210_3 526 q) elevenOneWires210_3_0 elevenOneWires210_3Suffix1 elevenOneOrbitOK210_3_0 elevenOneOrbitOK210_3Suffix1

theorem elevenOneOrbitOK210_3 : ∀ q∈elevenOneWires210_3, orbitChoiceValid elevenOneShape210 elevenOneFix210_3 526 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenOneShape210 elevenOneFix210_3 526 q (by decide +kernel) (elevenOneOrbitOK210_3Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
