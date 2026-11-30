import CardinalityElevenFiveCubeSeedTree7Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFiveCubeSeedOrbitOK7_2_0 : ∀ q∈elevenFiveCubeSeedWires7_2_0, orbitChoiceFast elevenFiveCubeSeedShape7 elevenFiveCubeSeedFix7_2 107 q := by decide +kernel
private theorem elevenFiveCubeSeedOrbitOK7_2_1 : ∀ q∈elevenFiveCubeSeedWires7_2_1, orbitChoiceFast elevenFiveCubeSeedShape7 elevenFiveCubeSeedFix7_2 107 q := by decide +kernel
private theorem elevenFiveCubeSeedOrbitOK7_2_2 : ∀ q∈elevenFiveCubeSeedWires7_2_2, orbitChoiceFast elevenFiveCubeSeedShape7 elevenFiveCubeSeedFix7_2 107 q := by decide +kernel
private theorem elevenFiveCubeSeedOrbitOK7_2_3 : ∀ q∈elevenFiveCubeSeedWires7_2_3, orbitChoiceFast elevenFiveCubeSeedShape7 elevenFiveCubeSeedFix7_2 107 q := by decide +kernel
private theorem elevenFiveCubeSeedOrbitOK7_2Suffix2 : ∀ q∈elevenFiveCubeSeedWires7_2Suffix2, orbitChoiceFast elevenFiveCubeSeedShape7 elevenFiveCubeSeedFix7_2 107 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFiveCubeSeedShape7 elevenFiveCubeSeedFix7_2 107 q) elevenFiveCubeSeedWires7_2_2 elevenFiveCubeSeedWires7_2_3 elevenFiveCubeSeedOrbitOK7_2_2 elevenFiveCubeSeedOrbitOK7_2_3
private theorem elevenFiveCubeSeedOrbitOK7_2Suffix1 : ∀ q∈elevenFiveCubeSeedWires7_2Suffix1, orbitChoiceFast elevenFiveCubeSeedShape7 elevenFiveCubeSeedFix7_2 107 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFiveCubeSeedShape7 elevenFiveCubeSeedFix7_2 107 q) elevenFiveCubeSeedWires7_2_1 elevenFiveCubeSeedWires7_2Suffix2 elevenFiveCubeSeedOrbitOK7_2_1 elevenFiveCubeSeedOrbitOK7_2Suffix2
private theorem elevenFiveCubeSeedOrbitOK7_2Suffix0 : ∀ q∈elevenFiveCubeSeedWires7_2Suffix0, orbitChoiceFast elevenFiveCubeSeedShape7 elevenFiveCubeSeedFix7_2 107 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFiveCubeSeedShape7 elevenFiveCubeSeedFix7_2 107 q) elevenFiveCubeSeedWires7_2_0 elevenFiveCubeSeedWires7_2Suffix1 elevenFiveCubeSeedOrbitOK7_2_0 elevenFiveCubeSeedOrbitOK7_2Suffix1

theorem elevenFiveCubeSeedOrbitOK7_2 : ∀ q∈elevenFiveCubeSeedWires7_2, orbitChoiceValid elevenFiveCubeSeedShape7 elevenFiveCubeSeedFix7_2 107 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFiveCubeSeedShape7 elevenFiveCubeSeedFix7_2 107 q (by decide +kernel) (elevenFiveCubeSeedOrbitOK7_2Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
