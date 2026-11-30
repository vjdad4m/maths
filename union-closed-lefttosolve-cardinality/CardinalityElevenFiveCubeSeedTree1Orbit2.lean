import CardinalityElevenFiveCubeSeedTree1Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFiveCubeSeedOrbitOK1_2_0 : ∀ q∈elevenFiveCubeSeedWires1_2_0, orbitChoiceFast elevenFiveCubeSeedShape1 elevenFiveCubeSeedFix1_2 107 q := by decide +kernel
private theorem elevenFiveCubeSeedOrbitOK1_2_1 : ∀ q∈elevenFiveCubeSeedWires1_2_1, orbitChoiceFast elevenFiveCubeSeedShape1 elevenFiveCubeSeedFix1_2 107 q := by decide +kernel
private theorem elevenFiveCubeSeedOrbitOK1_2_2 : ∀ q∈elevenFiveCubeSeedWires1_2_2, orbitChoiceFast elevenFiveCubeSeedShape1 elevenFiveCubeSeedFix1_2 107 q := by decide +kernel
private theorem elevenFiveCubeSeedOrbitOK1_2_3 : ∀ q∈elevenFiveCubeSeedWires1_2_3, orbitChoiceFast elevenFiveCubeSeedShape1 elevenFiveCubeSeedFix1_2 107 q := by decide +kernel
private theorem elevenFiveCubeSeedOrbitOK1_2Suffix2 : ∀ q∈elevenFiveCubeSeedWires1_2Suffix2, orbitChoiceFast elevenFiveCubeSeedShape1 elevenFiveCubeSeedFix1_2 107 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFiveCubeSeedShape1 elevenFiveCubeSeedFix1_2 107 q) elevenFiveCubeSeedWires1_2_2 elevenFiveCubeSeedWires1_2_3 elevenFiveCubeSeedOrbitOK1_2_2 elevenFiveCubeSeedOrbitOK1_2_3
private theorem elevenFiveCubeSeedOrbitOK1_2Suffix1 : ∀ q∈elevenFiveCubeSeedWires1_2Suffix1, orbitChoiceFast elevenFiveCubeSeedShape1 elevenFiveCubeSeedFix1_2 107 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFiveCubeSeedShape1 elevenFiveCubeSeedFix1_2 107 q) elevenFiveCubeSeedWires1_2_1 elevenFiveCubeSeedWires1_2Suffix2 elevenFiveCubeSeedOrbitOK1_2_1 elevenFiveCubeSeedOrbitOK1_2Suffix2
private theorem elevenFiveCubeSeedOrbitOK1_2Suffix0 : ∀ q∈elevenFiveCubeSeedWires1_2Suffix0, orbitChoiceFast elevenFiveCubeSeedShape1 elevenFiveCubeSeedFix1_2 107 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFiveCubeSeedShape1 elevenFiveCubeSeedFix1_2 107 q) elevenFiveCubeSeedWires1_2_0 elevenFiveCubeSeedWires1_2Suffix1 elevenFiveCubeSeedOrbitOK1_2_0 elevenFiveCubeSeedOrbitOK1_2Suffix1

theorem elevenFiveCubeSeedOrbitOK1_2 : ∀ q∈elevenFiveCubeSeedWires1_2, orbitChoiceValid elevenFiveCubeSeedShape1 elevenFiveCubeSeedFix1_2 107 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFiveCubeSeedShape1 elevenFiveCubeSeedFix1_2 107 q (by decide +kernel) (elevenFiveCubeSeedOrbitOK1_2Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
