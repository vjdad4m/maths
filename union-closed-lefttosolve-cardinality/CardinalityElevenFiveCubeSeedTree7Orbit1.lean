import CardinalityElevenFiveCubeSeedTree7Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFiveCubeSeedOrbitOK7_1_0 : ∀ q∈elevenFiveCubeSeedWires7_1_0, orbitChoiceFast elevenFiveCubeSeedShape7 elevenFiveCubeSeedFix7_1 99 q := by decide +kernel
private theorem elevenFiveCubeSeedOrbitOK7_1_1 : ∀ q∈elevenFiveCubeSeedWires7_1_1, orbitChoiceFast elevenFiveCubeSeedShape7 elevenFiveCubeSeedFix7_1 99 q := by decide +kernel
private theorem elevenFiveCubeSeedOrbitOK7_1_2 : ∀ q∈elevenFiveCubeSeedWires7_1_2, orbitChoiceFast elevenFiveCubeSeedShape7 elevenFiveCubeSeedFix7_1 99 q := by decide +kernel
private theorem elevenFiveCubeSeedOrbitOK7_1_3 : ∀ q∈elevenFiveCubeSeedWires7_1_3, orbitChoiceFast elevenFiveCubeSeedShape7 elevenFiveCubeSeedFix7_1 99 q := by decide +kernel
private theorem elevenFiveCubeSeedOrbitOK7_1Suffix2 : ∀ q∈elevenFiveCubeSeedWires7_1Suffix2, orbitChoiceFast elevenFiveCubeSeedShape7 elevenFiveCubeSeedFix7_1 99 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFiveCubeSeedShape7 elevenFiveCubeSeedFix7_1 99 q) elevenFiveCubeSeedWires7_1_2 elevenFiveCubeSeedWires7_1_3 elevenFiveCubeSeedOrbitOK7_1_2 elevenFiveCubeSeedOrbitOK7_1_3
private theorem elevenFiveCubeSeedOrbitOK7_1Suffix1 : ∀ q∈elevenFiveCubeSeedWires7_1Suffix1, orbitChoiceFast elevenFiveCubeSeedShape7 elevenFiveCubeSeedFix7_1 99 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFiveCubeSeedShape7 elevenFiveCubeSeedFix7_1 99 q) elevenFiveCubeSeedWires7_1_1 elevenFiveCubeSeedWires7_1Suffix2 elevenFiveCubeSeedOrbitOK7_1_1 elevenFiveCubeSeedOrbitOK7_1Suffix2
private theorem elevenFiveCubeSeedOrbitOK7_1Suffix0 : ∀ q∈elevenFiveCubeSeedWires7_1Suffix0, orbitChoiceFast elevenFiveCubeSeedShape7 elevenFiveCubeSeedFix7_1 99 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFiveCubeSeedShape7 elevenFiveCubeSeedFix7_1 99 q) elevenFiveCubeSeedWires7_1_0 elevenFiveCubeSeedWires7_1Suffix1 elevenFiveCubeSeedOrbitOK7_1_0 elevenFiveCubeSeedOrbitOK7_1Suffix1

theorem elevenFiveCubeSeedOrbitOK7_1 : ∀ q∈elevenFiveCubeSeedWires7_1, orbitChoiceValid elevenFiveCubeSeedShape7 elevenFiveCubeSeedFix7_1 99 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFiveCubeSeedShape7 elevenFiveCubeSeedFix7_1 99 q (by decide +kernel) (elevenFiveCubeSeedOrbitOK7_1Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
