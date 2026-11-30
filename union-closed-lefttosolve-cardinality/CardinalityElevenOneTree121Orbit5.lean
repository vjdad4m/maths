import CardinalityElevenOneTree121Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenOneOrbitOK121_5_0 : ∀ q∈elevenOneWires121_5_0, orbitChoiceFast elevenOneShape121 elevenOneFix121_5 400 q := by decide +kernel
private theorem elevenOneOrbitOK121_5_1 : ∀ q∈elevenOneWires121_5_1, orbitChoiceFast elevenOneShape121 elevenOneFix121_5 400 q := by decide +kernel
private theorem elevenOneOrbitOK121_5_2 : ∀ q∈elevenOneWires121_5_2, orbitChoiceFast elevenOneShape121 elevenOneFix121_5 400 q := by decide +kernel
private theorem elevenOneOrbitOK121_5Suffix1 : ∀ q∈elevenOneWires121_5Suffix1, orbitChoiceFast elevenOneShape121 elevenOneFix121_5 400 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenOneShape121 elevenOneFix121_5 400 q) elevenOneWires121_5_1 elevenOneWires121_5_2 elevenOneOrbitOK121_5_1 elevenOneOrbitOK121_5_2
private theorem elevenOneOrbitOK121_5Suffix0 : ∀ q∈elevenOneWires121_5Suffix0, orbitChoiceFast elevenOneShape121 elevenOneFix121_5 400 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenOneShape121 elevenOneFix121_5 400 q) elevenOneWires121_5_0 elevenOneWires121_5Suffix1 elevenOneOrbitOK121_5_0 elevenOneOrbitOK121_5Suffix1

theorem elevenOneOrbitOK121_5 : ∀ q∈elevenOneWires121_5, orbitChoiceValid elevenOneShape121 elevenOneFix121_5 400 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenOneShape121 elevenOneFix121_5 400 q (by decide +kernel) (elevenOneOrbitOK121_5Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
