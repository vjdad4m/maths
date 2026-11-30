import CardinalityElevenOneTree121Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenOneOrbitOK121_2_0 : ∀ q∈elevenOneWires121_2_0, orbitChoiceFast elevenOneShape121 elevenOneFix121_2 240 q := by decide +kernel
private theorem elevenOneOrbitOK121_2_1 : ∀ q∈elevenOneWires121_2_1, orbitChoiceFast elevenOneShape121 elevenOneFix121_2 240 q := by decide +kernel
private theorem elevenOneOrbitOK121_2_2 : ∀ q∈elevenOneWires121_2_2, orbitChoiceFast elevenOneShape121 elevenOneFix121_2 240 q := by decide +kernel
private theorem elevenOneOrbitOK121_2_3 : ∀ q∈elevenOneWires121_2_3, orbitChoiceFast elevenOneShape121 elevenOneFix121_2 240 q := by decide +kernel
private theorem elevenOneOrbitOK121_2_4 : ∀ q∈elevenOneWires121_2_4, orbitChoiceFast elevenOneShape121 elevenOneFix121_2 240 q := by decide +kernel
private theorem elevenOneOrbitOK121_2Suffix3 : ∀ q∈elevenOneWires121_2Suffix3, orbitChoiceFast elevenOneShape121 elevenOneFix121_2 240 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenOneShape121 elevenOneFix121_2 240 q) elevenOneWires121_2_3 elevenOneWires121_2_4 elevenOneOrbitOK121_2_3 elevenOneOrbitOK121_2_4
private theorem elevenOneOrbitOK121_2Suffix2 : ∀ q∈elevenOneWires121_2Suffix2, orbitChoiceFast elevenOneShape121 elevenOneFix121_2 240 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenOneShape121 elevenOneFix121_2 240 q) elevenOneWires121_2_2 elevenOneWires121_2Suffix3 elevenOneOrbitOK121_2_2 elevenOneOrbitOK121_2Suffix3
private theorem elevenOneOrbitOK121_2Suffix1 : ∀ q∈elevenOneWires121_2Suffix1, orbitChoiceFast elevenOneShape121 elevenOneFix121_2 240 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenOneShape121 elevenOneFix121_2 240 q) elevenOneWires121_2_1 elevenOneWires121_2Suffix2 elevenOneOrbitOK121_2_1 elevenOneOrbitOK121_2Suffix2
private theorem elevenOneOrbitOK121_2Suffix0 : ∀ q∈elevenOneWires121_2Suffix0, orbitChoiceFast elevenOneShape121 elevenOneFix121_2 240 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenOneShape121 elevenOneFix121_2 240 q) elevenOneWires121_2_0 elevenOneWires121_2Suffix1 elevenOneOrbitOK121_2_0 elevenOneOrbitOK121_2Suffix1

theorem elevenOneOrbitOK121_2 : ∀ q∈elevenOneWires121_2, orbitChoiceValid elevenOneShape121 elevenOneFix121_2 240 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenOneShape121 elevenOneFix121_2 240 q (by decide +kernel) (elevenOneOrbitOK121_2Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
