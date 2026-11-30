import CardinalityElevenFiveCubeSeedTree4Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFiveCubeSeedOrbitOK4_3_0 : ∀ q∈elevenFiveCubeSeedWires4_3_0, orbitChoiceFast elevenFiveCubeSeedShape4 elevenFiveCubeSeedFix4_3 97 q := by decide +kernel
private theorem elevenFiveCubeSeedOrbitOK4_3_1 : ∀ q∈elevenFiveCubeSeedWires4_3_1, orbitChoiceFast elevenFiveCubeSeedShape4 elevenFiveCubeSeedFix4_3 97 q := by decide +kernel
private theorem elevenFiveCubeSeedOrbitOK4_3Suffix0 : ∀ q∈elevenFiveCubeSeedWires4_3Suffix0, orbitChoiceFast elevenFiveCubeSeedShape4 elevenFiveCubeSeedFix4_3 97 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFiveCubeSeedShape4 elevenFiveCubeSeedFix4_3 97 q) elevenFiveCubeSeedWires4_3_0 elevenFiveCubeSeedWires4_3_1 elevenFiveCubeSeedOrbitOK4_3_0 elevenFiveCubeSeedOrbitOK4_3_1

theorem elevenFiveCubeSeedOrbitOK4_3 : ∀ q∈elevenFiveCubeSeedWires4_3, orbitChoiceValid elevenFiveCubeSeedShape4 elevenFiveCubeSeedFix4_3 97 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFiveCubeSeedShape4 elevenFiveCubeSeedFix4_3 97 q (by decide +kernel) (elevenFiveCubeSeedOrbitOK4_3Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
