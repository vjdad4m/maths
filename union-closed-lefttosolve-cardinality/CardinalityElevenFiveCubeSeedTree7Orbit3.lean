import CardinalityElevenFiveCubeSeedTree7Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFiveCubeSeedOrbitOK7_3_0 : ∀ q∈elevenFiveCubeSeedWires7_3_0, orbitChoiceFast elevenFiveCubeSeedShape7 elevenFiveCubeSeedFix7_3 224 q := by decide +kernel
private theorem elevenFiveCubeSeedOrbitOK7_3_1 : ∀ q∈elevenFiveCubeSeedWires7_3_1, orbitChoiceFast elevenFiveCubeSeedShape7 elevenFiveCubeSeedFix7_3 224 q := by decide +kernel
private theorem elevenFiveCubeSeedOrbitOK7_3_2 : ∀ q∈elevenFiveCubeSeedWires7_3_2, orbitChoiceFast elevenFiveCubeSeedShape7 elevenFiveCubeSeedFix7_3 224 q := by decide +kernel
private theorem elevenFiveCubeSeedOrbitOK7_3Suffix1 : ∀ q∈elevenFiveCubeSeedWires7_3Suffix1, orbitChoiceFast elevenFiveCubeSeedShape7 elevenFiveCubeSeedFix7_3 224 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFiveCubeSeedShape7 elevenFiveCubeSeedFix7_3 224 q) elevenFiveCubeSeedWires7_3_1 elevenFiveCubeSeedWires7_3_2 elevenFiveCubeSeedOrbitOK7_3_1 elevenFiveCubeSeedOrbitOK7_3_2
private theorem elevenFiveCubeSeedOrbitOK7_3Suffix0 : ∀ q∈elevenFiveCubeSeedWires7_3Suffix0, orbitChoiceFast elevenFiveCubeSeedShape7 elevenFiveCubeSeedFix7_3 224 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFiveCubeSeedShape7 elevenFiveCubeSeedFix7_3 224 q) elevenFiveCubeSeedWires7_3_0 elevenFiveCubeSeedWires7_3Suffix1 elevenFiveCubeSeedOrbitOK7_3_0 elevenFiveCubeSeedOrbitOK7_3Suffix1

theorem elevenFiveCubeSeedOrbitOK7_3 : ∀ q∈elevenFiveCubeSeedWires7_3, orbitChoiceValid elevenFiveCubeSeedShape7 elevenFiveCubeSeedFix7_3 224 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFiveCubeSeedShape7 elevenFiveCubeSeedFix7_3 224 q (by decide +kernel) (elevenFiveCubeSeedOrbitOK7_3Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
