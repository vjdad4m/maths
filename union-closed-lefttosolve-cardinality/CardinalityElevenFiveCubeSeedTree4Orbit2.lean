import CardinalityElevenFiveCubeSeedTree4Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFiveCubeSeedOrbitOK4_2_0 : ∀ q∈elevenFiveCubeSeedWires4_2_0, orbitChoiceFast elevenFiveCubeSeedShape4 elevenFiveCubeSeedFix4_2 225 q := by decide +kernel
private theorem elevenFiveCubeSeedOrbitOK4_2_1 : ∀ q∈elevenFiveCubeSeedWires4_2_1, orbitChoiceFast elevenFiveCubeSeedShape4 elevenFiveCubeSeedFix4_2 225 q := by decide +kernel
private theorem elevenFiveCubeSeedOrbitOK4_2_2 : ∀ q∈elevenFiveCubeSeedWires4_2_2, orbitChoiceFast elevenFiveCubeSeedShape4 elevenFiveCubeSeedFix4_2 225 q := by decide +kernel
private theorem elevenFiveCubeSeedOrbitOK4_2Suffix1 : ∀ q∈elevenFiveCubeSeedWires4_2Suffix1, orbitChoiceFast elevenFiveCubeSeedShape4 elevenFiveCubeSeedFix4_2 225 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFiveCubeSeedShape4 elevenFiveCubeSeedFix4_2 225 q) elevenFiveCubeSeedWires4_2_1 elevenFiveCubeSeedWires4_2_2 elevenFiveCubeSeedOrbitOK4_2_1 elevenFiveCubeSeedOrbitOK4_2_2
private theorem elevenFiveCubeSeedOrbitOK4_2Suffix0 : ∀ q∈elevenFiveCubeSeedWires4_2Suffix0, orbitChoiceFast elevenFiveCubeSeedShape4 elevenFiveCubeSeedFix4_2 225 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFiveCubeSeedShape4 elevenFiveCubeSeedFix4_2 225 q) elevenFiveCubeSeedWires4_2_0 elevenFiveCubeSeedWires4_2Suffix1 elevenFiveCubeSeedOrbitOK4_2_0 elevenFiveCubeSeedOrbitOK4_2Suffix1

theorem elevenFiveCubeSeedOrbitOK4_2 : ∀ q∈elevenFiveCubeSeedWires4_2, orbitChoiceValid elevenFiveCubeSeedShape4 elevenFiveCubeSeedFix4_2 225 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFiveCubeSeedShape4 elevenFiveCubeSeedFix4_2 225 q (by decide +kernel) (elevenFiveCubeSeedOrbitOK4_2Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
