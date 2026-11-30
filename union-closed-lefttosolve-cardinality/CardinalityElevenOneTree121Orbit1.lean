import CardinalityElevenOneTree121Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenOneOrbitOK121_1_0 : ∀ q∈elevenOneWires121_1_0, orbitChoiceFast elevenOneShape121 elevenOneFix121_1 112 q := by decide +kernel
private theorem elevenOneOrbitOK121_1_1 : ∀ q∈elevenOneWires121_1_1, orbitChoiceFast elevenOneShape121 elevenOneFix121_1 112 q := by decide +kernel
private theorem elevenOneOrbitOK121_1_2 : ∀ q∈elevenOneWires121_1_2, orbitChoiceFast elevenOneShape121 elevenOneFix121_1 112 q := by decide +kernel
private theorem elevenOneOrbitOK121_1_3 : ∀ q∈elevenOneWires121_1_3, orbitChoiceFast elevenOneShape121 elevenOneFix121_1 112 q := by decide +kernel
private theorem elevenOneOrbitOK121_1_4 : ∀ q∈elevenOneWires121_1_4, orbitChoiceFast elevenOneShape121 elevenOneFix121_1 112 q := by decide +kernel
private theorem elevenOneOrbitOK121_1Suffix3 : ∀ q∈elevenOneWires121_1Suffix3, orbitChoiceFast elevenOneShape121 elevenOneFix121_1 112 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenOneShape121 elevenOneFix121_1 112 q) elevenOneWires121_1_3 elevenOneWires121_1_4 elevenOneOrbitOK121_1_3 elevenOneOrbitOK121_1_4
private theorem elevenOneOrbitOK121_1Suffix2 : ∀ q∈elevenOneWires121_1Suffix2, orbitChoiceFast elevenOneShape121 elevenOneFix121_1 112 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenOneShape121 elevenOneFix121_1 112 q) elevenOneWires121_1_2 elevenOneWires121_1Suffix3 elevenOneOrbitOK121_1_2 elevenOneOrbitOK121_1Suffix3
private theorem elevenOneOrbitOK121_1Suffix1 : ∀ q∈elevenOneWires121_1Suffix1, orbitChoiceFast elevenOneShape121 elevenOneFix121_1 112 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenOneShape121 elevenOneFix121_1 112 q) elevenOneWires121_1_1 elevenOneWires121_1Suffix2 elevenOneOrbitOK121_1_1 elevenOneOrbitOK121_1Suffix2
private theorem elevenOneOrbitOK121_1Suffix0 : ∀ q∈elevenOneWires121_1Suffix0, orbitChoiceFast elevenOneShape121 elevenOneFix121_1 112 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenOneShape121 elevenOneFix121_1 112 q) elevenOneWires121_1_0 elevenOneWires121_1Suffix1 elevenOneOrbitOK121_1_0 elevenOneOrbitOK121_1Suffix1

theorem elevenOneOrbitOK121_1 : ∀ q∈elevenOneWires121_1, orbitChoiceValid elevenOneShape121 elevenOneFix121_1 112 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenOneShape121 elevenOneFix121_1 112 q (by decide +kernel) (elevenOneOrbitOK121_1Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
