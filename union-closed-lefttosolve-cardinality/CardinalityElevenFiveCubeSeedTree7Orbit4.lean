import CardinalityElevenFiveCubeSeedTree7Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFiveCubeSeedOrbitOK7_4_0 : ∀ q∈elevenFiveCubeSeedWires7_4_0, orbitChoiceFast elevenFiveCubeSeedShape7 elevenFiveCubeSeedFix7_4 225 q := by decide +kernel
private theorem elevenFiveCubeSeedOrbitOK7_4_1 : ∀ q∈elevenFiveCubeSeedWires7_4_1, orbitChoiceFast elevenFiveCubeSeedShape7 elevenFiveCubeSeedFix7_4 225 q := by decide +kernel
private theorem elevenFiveCubeSeedOrbitOK7_4_2 : ∀ q∈elevenFiveCubeSeedWires7_4_2, orbitChoiceFast elevenFiveCubeSeedShape7 elevenFiveCubeSeedFix7_4 225 q := by decide +kernel
private theorem elevenFiveCubeSeedOrbitOK7_4Suffix1 : ∀ q∈elevenFiveCubeSeedWires7_4Suffix1, orbitChoiceFast elevenFiveCubeSeedShape7 elevenFiveCubeSeedFix7_4 225 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFiveCubeSeedShape7 elevenFiveCubeSeedFix7_4 225 q) elevenFiveCubeSeedWires7_4_1 elevenFiveCubeSeedWires7_4_2 elevenFiveCubeSeedOrbitOK7_4_1 elevenFiveCubeSeedOrbitOK7_4_2
private theorem elevenFiveCubeSeedOrbitOK7_4Suffix0 : ∀ q∈elevenFiveCubeSeedWires7_4Suffix0, orbitChoiceFast elevenFiveCubeSeedShape7 elevenFiveCubeSeedFix7_4 225 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFiveCubeSeedShape7 elevenFiveCubeSeedFix7_4 225 q) elevenFiveCubeSeedWires7_4_0 elevenFiveCubeSeedWires7_4Suffix1 elevenFiveCubeSeedOrbitOK7_4_0 elevenFiveCubeSeedOrbitOK7_4Suffix1

theorem elevenFiveCubeSeedOrbitOK7_4 : ∀ q∈elevenFiveCubeSeedWires7_4, orbitChoiceValid elevenFiveCubeSeedShape7 elevenFiveCubeSeedFix7_4 225 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFiveCubeSeedShape7 elevenFiveCubeSeedFix7_4 225 q (by decide +kernel) (elevenFiveCubeSeedOrbitOK7_4Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
