import CardinalityElevenFiveCubeSeedTree1Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFiveCubeSeedOrbitOK1_1_0 : ∀ q∈elevenFiveCubeSeedWires1_1_0, orbitChoiceFast elevenFiveCubeSeedShape1 elevenFiveCubeSeedFix1_1 99 q := by decide +kernel
private theorem elevenFiveCubeSeedOrbitOK1_1_1 : ∀ q∈elevenFiveCubeSeedWires1_1_1, orbitChoiceFast elevenFiveCubeSeedShape1 elevenFiveCubeSeedFix1_1 99 q := by decide +kernel
private theorem elevenFiveCubeSeedOrbitOK1_1_2 : ∀ q∈elevenFiveCubeSeedWires1_1_2, orbitChoiceFast elevenFiveCubeSeedShape1 elevenFiveCubeSeedFix1_1 99 q := by decide +kernel
private theorem elevenFiveCubeSeedOrbitOK1_1_3 : ∀ q∈elevenFiveCubeSeedWires1_1_3, orbitChoiceFast elevenFiveCubeSeedShape1 elevenFiveCubeSeedFix1_1 99 q := by decide +kernel
private theorem elevenFiveCubeSeedOrbitOK1_1Suffix2 : ∀ q∈elevenFiveCubeSeedWires1_1Suffix2, orbitChoiceFast elevenFiveCubeSeedShape1 elevenFiveCubeSeedFix1_1 99 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFiveCubeSeedShape1 elevenFiveCubeSeedFix1_1 99 q) elevenFiveCubeSeedWires1_1_2 elevenFiveCubeSeedWires1_1_3 elevenFiveCubeSeedOrbitOK1_1_2 elevenFiveCubeSeedOrbitOK1_1_3
private theorem elevenFiveCubeSeedOrbitOK1_1Suffix1 : ∀ q∈elevenFiveCubeSeedWires1_1Suffix1, orbitChoiceFast elevenFiveCubeSeedShape1 elevenFiveCubeSeedFix1_1 99 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFiveCubeSeedShape1 elevenFiveCubeSeedFix1_1 99 q) elevenFiveCubeSeedWires1_1_1 elevenFiveCubeSeedWires1_1Suffix2 elevenFiveCubeSeedOrbitOK1_1_1 elevenFiveCubeSeedOrbitOK1_1Suffix2
private theorem elevenFiveCubeSeedOrbitOK1_1Suffix0 : ∀ q∈elevenFiveCubeSeedWires1_1Suffix0, orbitChoiceFast elevenFiveCubeSeedShape1 elevenFiveCubeSeedFix1_1 99 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFiveCubeSeedShape1 elevenFiveCubeSeedFix1_1 99 q) elevenFiveCubeSeedWires1_1_0 elevenFiveCubeSeedWires1_1Suffix1 elevenFiveCubeSeedOrbitOK1_1_0 elevenFiveCubeSeedOrbitOK1_1Suffix1

theorem elevenFiveCubeSeedOrbitOK1_1 : ∀ q∈elevenFiveCubeSeedWires1_1, orbitChoiceValid elevenFiveCubeSeedShape1 elevenFiveCubeSeedFix1_1 99 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFiveCubeSeedShape1 elevenFiveCubeSeedFix1_1 99 q (by decide +kernel) (elevenFiveCubeSeedOrbitOK1_1Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
