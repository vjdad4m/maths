import CardinalityElevenFiveCubeSeedTree0Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFiveCubeSeedOrbitOK0_3_0 : ∀ q∈elevenFiveCubeSeedWires0_3_0, orbitChoiceFast elevenFiveCubeSeedShape0 elevenFiveCubeSeedFix0_3 109 q := by decide +kernel
private theorem elevenFiveCubeSeedOrbitOK0_3_1 : ∀ q∈elevenFiveCubeSeedWires0_3_1, orbitChoiceFast elevenFiveCubeSeedShape0 elevenFiveCubeSeedFix0_3 109 q := by decide +kernel
private theorem elevenFiveCubeSeedOrbitOK0_3_2 : ∀ q∈elevenFiveCubeSeedWires0_3_2, orbitChoiceFast elevenFiveCubeSeedShape0 elevenFiveCubeSeedFix0_3 109 q := by decide +kernel
private theorem elevenFiveCubeSeedOrbitOK0_3_3 : ∀ q∈elevenFiveCubeSeedWires0_3_3, orbitChoiceFast elevenFiveCubeSeedShape0 elevenFiveCubeSeedFix0_3 109 q := by decide +kernel
private theorem elevenFiveCubeSeedOrbitOK0_3Suffix2 : ∀ q∈elevenFiveCubeSeedWires0_3Suffix2, orbitChoiceFast elevenFiveCubeSeedShape0 elevenFiveCubeSeedFix0_3 109 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFiveCubeSeedShape0 elevenFiveCubeSeedFix0_3 109 q) elevenFiveCubeSeedWires0_3_2 elevenFiveCubeSeedWires0_3_3 elevenFiveCubeSeedOrbitOK0_3_2 elevenFiveCubeSeedOrbitOK0_3_3
private theorem elevenFiveCubeSeedOrbitOK0_3Suffix1 : ∀ q∈elevenFiveCubeSeedWires0_3Suffix1, orbitChoiceFast elevenFiveCubeSeedShape0 elevenFiveCubeSeedFix0_3 109 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFiveCubeSeedShape0 elevenFiveCubeSeedFix0_3 109 q) elevenFiveCubeSeedWires0_3_1 elevenFiveCubeSeedWires0_3Suffix2 elevenFiveCubeSeedOrbitOK0_3_1 elevenFiveCubeSeedOrbitOK0_3Suffix2
private theorem elevenFiveCubeSeedOrbitOK0_3Suffix0 : ∀ q∈elevenFiveCubeSeedWires0_3Suffix0, orbitChoiceFast elevenFiveCubeSeedShape0 elevenFiveCubeSeedFix0_3 109 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFiveCubeSeedShape0 elevenFiveCubeSeedFix0_3 109 q) elevenFiveCubeSeedWires0_3_0 elevenFiveCubeSeedWires0_3Suffix1 elevenFiveCubeSeedOrbitOK0_3_0 elevenFiveCubeSeedOrbitOK0_3Suffix1

theorem elevenFiveCubeSeedOrbitOK0_3 : ∀ q∈elevenFiveCubeSeedWires0_3, orbitChoiceValid elevenFiveCubeSeedShape0 elevenFiveCubeSeedFix0_3 109 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFiveCubeSeedShape0 elevenFiveCubeSeedFix0_3 109 q (by decide +kernel) (elevenFiveCubeSeedOrbitOK0_3Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
