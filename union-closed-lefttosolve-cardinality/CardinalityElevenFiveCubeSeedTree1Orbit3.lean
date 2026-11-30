import CardinalityElevenFiveCubeSeedTree1Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFiveCubeSeedOrbitOK1_3_0 : ∀ q∈elevenFiveCubeSeedWires1_3_0, orbitChoiceFast elevenFiveCubeSeedShape1 elevenFiveCubeSeedFix1_3 224 q := by decide +kernel
private theorem elevenFiveCubeSeedOrbitOK1_3_1 : ∀ q∈elevenFiveCubeSeedWires1_3_1, orbitChoiceFast elevenFiveCubeSeedShape1 elevenFiveCubeSeedFix1_3 224 q := by decide +kernel
private theorem elevenFiveCubeSeedOrbitOK1_3_2 : ∀ q∈elevenFiveCubeSeedWires1_3_2, orbitChoiceFast elevenFiveCubeSeedShape1 elevenFiveCubeSeedFix1_3 224 q := by decide +kernel
private theorem elevenFiveCubeSeedOrbitOK1_3Suffix1 : ∀ q∈elevenFiveCubeSeedWires1_3Suffix1, orbitChoiceFast elevenFiveCubeSeedShape1 elevenFiveCubeSeedFix1_3 224 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFiveCubeSeedShape1 elevenFiveCubeSeedFix1_3 224 q) elevenFiveCubeSeedWires1_3_1 elevenFiveCubeSeedWires1_3_2 elevenFiveCubeSeedOrbitOK1_3_1 elevenFiveCubeSeedOrbitOK1_3_2
private theorem elevenFiveCubeSeedOrbitOK1_3Suffix0 : ∀ q∈elevenFiveCubeSeedWires1_3Suffix0, orbitChoiceFast elevenFiveCubeSeedShape1 elevenFiveCubeSeedFix1_3 224 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFiveCubeSeedShape1 elevenFiveCubeSeedFix1_3 224 q) elevenFiveCubeSeedWires1_3_0 elevenFiveCubeSeedWires1_3Suffix1 elevenFiveCubeSeedOrbitOK1_3_0 elevenFiveCubeSeedOrbitOK1_3Suffix1

theorem elevenFiveCubeSeedOrbitOK1_3 : ∀ q∈elevenFiveCubeSeedWires1_3, orbitChoiceValid elevenFiveCubeSeedShape1 elevenFiveCubeSeedFix1_3 224 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFiveCubeSeedShape1 elevenFiveCubeSeedFix1_3 224 q (by decide +kernel) (elevenFiveCubeSeedOrbitOK1_3Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
