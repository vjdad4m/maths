import CardinalityElevenFiveCubeSeedTree4Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFiveCubeSeedOrbitOK4_1_0 : ∀ q∈elevenFiveCubeSeedWires4_1_0, orbitChoiceFast elevenFiveCubeSeedShape4 elevenFiveCubeSeedFix4_1 224 q := by decide +kernel
private theorem elevenFiveCubeSeedOrbitOK4_1_1 : ∀ q∈elevenFiveCubeSeedWires4_1_1, orbitChoiceFast elevenFiveCubeSeedShape4 elevenFiveCubeSeedFix4_1 224 q := by decide +kernel
private theorem elevenFiveCubeSeedOrbitOK4_1_2 : ∀ q∈elevenFiveCubeSeedWires4_1_2, orbitChoiceFast elevenFiveCubeSeedShape4 elevenFiveCubeSeedFix4_1 224 q := by decide +kernel
private theorem elevenFiveCubeSeedOrbitOK4_1Suffix1 : ∀ q∈elevenFiveCubeSeedWires4_1Suffix1, orbitChoiceFast elevenFiveCubeSeedShape4 elevenFiveCubeSeedFix4_1 224 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFiveCubeSeedShape4 elevenFiveCubeSeedFix4_1 224 q) elevenFiveCubeSeedWires4_1_1 elevenFiveCubeSeedWires4_1_2 elevenFiveCubeSeedOrbitOK4_1_1 elevenFiveCubeSeedOrbitOK4_1_2
private theorem elevenFiveCubeSeedOrbitOK4_1Suffix0 : ∀ q∈elevenFiveCubeSeedWires4_1Suffix0, orbitChoiceFast elevenFiveCubeSeedShape4 elevenFiveCubeSeedFix4_1 224 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFiveCubeSeedShape4 elevenFiveCubeSeedFix4_1 224 q) elevenFiveCubeSeedWires4_1_0 elevenFiveCubeSeedWires4_1Suffix1 elevenFiveCubeSeedOrbitOK4_1_0 elevenFiveCubeSeedOrbitOK4_1Suffix1

theorem elevenFiveCubeSeedOrbitOK4_1 : ∀ q∈elevenFiveCubeSeedWires4_1, orbitChoiceValid elevenFiveCubeSeedShape4 elevenFiveCubeSeedFix4_1 224 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFiveCubeSeedShape4 elevenFiveCubeSeedFix4_1 224 q (by decide +kernel) (elevenFiveCubeSeedOrbitOK4_1Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
