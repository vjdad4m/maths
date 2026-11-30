import CardinalityElevenFiveCubeSeedTree0Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFiveCubeSeedOrbitOK0_1_0 : ∀ q∈elevenFiveCubeSeedWires0_1_0, orbitChoiceFast elevenFiveCubeSeedShape0 elevenFiveCubeSeedFix0_1 97 q := by decide +kernel
private theorem elevenFiveCubeSeedOrbitOK0_1_1 : ∀ q∈elevenFiveCubeSeedWires0_1_1, orbitChoiceFast elevenFiveCubeSeedShape0 elevenFiveCubeSeedFix0_1 97 q := by decide +kernel
private theorem elevenFiveCubeSeedOrbitOK0_1_2 : ∀ q∈elevenFiveCubeSeedWires0_1_2, orbitChoiceFast elevenFiveCubeSeedShape0 elevenFiveCubeSeedFix0_1 97 q := by decide +kernel
private theorem elevenFiveCubeSeedOrbitOK0_1_3 : ∀ q∈elevenFiveCubeSeedWires0_1_3, orbitChoiceFast elevenFiveCubeSeedShape0 elevenFiveCubeSeedFix0_1 97 q := by decide +kernel
private theorem elevenFiveCubeSeedOrbitOK0_1Suffix2 : ∀ q∈elevenFiveCubeSeedWires0_1Suffix2, orbitChoiceFast elevenFiveCubeSeedShape0 elevenFiveCubeSeedFix0_1 97 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFiveCubeSeedShape0 elevenFiveCubeSeedFix0_1 97 q) elevenFiveCubeSeedWires0_1_2 elevenFiveCubeSeedWires0_1_3 elevenFiveCubeSeedOrbitOK0_1_2 elevenFiveCubeSeedOrbitOK0_1_3
private theorem elevenFiveCubeSeedOrbitOK0_1Suffix1 : ∀ q∈elevenFiveCubeSeedWires0_1Suffix1, orbitChoiceFast elevenFiveCubeSeedShape0 elevenFiveCubeSeedFix0_1 97 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFiveCubeSeedShape0 elevenFiveCubeSeedFix0_1 97 q) elevenFiveCubeSeedWires0_1_1 elevenFiveCubeSeedWires0_1Suffix2 elevenFiveCubeSeedOrbitOK0_1_1 elevenFiveCubeSeedOrbitOK0_1Suffix2
private theorem elevenFiveCubeSeedOrbitOK0_1Suffix0 : ∀ q∈elevenFiveCubeSeedWires0_1Suffix0, orbitChoiceFast elevenFiveCubeSeedShape0 elevenFiveCubeSeedFix0_1 97 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFiveCubeSeedShape0 elevenFiveCubeSeedFix0_1 97 q) elevenFiveCubeSeedWires0_1_0 elevenFiveCubeSeedWires0_1Suffix1 elevenFiveCubeSeedOrbitOK0_1_0 elevenFiveCubeSeedOrbitOK0_1Suffix1

theorem elevenFiveCubeSeedOrbitOK0_1 : ∀ q∈elevenFiveCubeSeedWires0_1, orbitChoiceValid elevenFiveCubeSeedShape0 elevenFiveCubeSeedFix0_1 97 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFiveCubeSeedShape0 elevenFiveCubeSeedFix0_1 97 q (by decide +kernel) (elevenFiveCubeSeedOrbitOK0_1Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
