import CardinalityElevenFiveCubeSeedTree0Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFiveCubeSeedOrbitOK0_2_0 : ∀ q∈elevenFiveCubeSeedWires0_2_0, orbitChoiceFast elevenFiveCubeSeedShape0 elevenFiveCubeSeedFix0_2 225 q := by decide +kernel
private theorem elevenFiveCubeSeedOrbitOK0_2_1 : ∀ q∈elevenFiveCubeSeedWires0_2_1, orbitChoiceFast elevenFiveCubeSeedShape0 elevenFiveCubeSeedFix0_2 225 q := by decide +kernel
private theorem elevenFiveCubeSeedOrbitOK0_2_2 : ∀ q∈elevenFiveCubeSeedWires0_2_2, orbitChoiceFast elevenFiveCubeSeedShape0 elevenFiveCubeSeedFix0_2 225 q := by decide +kernel
private theorem elevenFiveCubeSeedOrbitOK0_2_3 : ∀ q∈elevenFiveCubeSeedWires0_2_3, orbitChoiceFast elevenFiveCubeSeedShape0 elevenFiveCubeSeedFix0_2 225 q := by decide +kernel
private theorem elevenFiveCubeSeedOrbitOK0_2_4 : ∀ q∈elevenFiveCubeSeedWires0_2_4, orbitChoiceFast elevenFiveCubeSeedShape0 elevenFiveCubeSeedFix0_2 225 q := by decide +kernel
private theorem elevenFiveCubeSeedOrbitOK0_2Suffix3 : ∀ q∈elevenFiveCubeSeedWires0_2Suffix3, orbitChoiceFast elevenFiveCubeSeedShape0 elevenFiveCubeSeedFix0_2 225 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFiveCubeSeedShape0 elevenFiveCubeSeedFix0_2 225 q) elevenFiveCubeSeedWires0_2_3 elevenFiveCubeSeedWires0_2_4 elevenFiveCubeSeedOrbitOK0_2_3 elevenFiveCubeSeedOrbitOK0_2_4
private theorem elevenFiveCubeSeedOrbitOK0_2Suffix2 : ∀ q∈elevenFiveCubeSeedWires0_2Suffix2, orbitChoiceFast elevenFiveCubeSeedShape0 elevenFiveCubeSeedFix0_2 225 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFiveCubeSeedShape0 elevenFiveCubeSeedFix0_2 225 q) elevenFiveCubeSeedWires0_2_2 elevenFiveCubeSeedWires0_2Suffix3 elevenFiveCubeSeedOrbitOK0_2_2 elevenFiveCubeSeedOrbitOK0_2Suffix3
private theorem elevenFiveCubeSeedOrbitOK0_2Suffix1 : ∀ q∈elevenFiveCubeSeedWires0_2Suffix1, orbitChoiceFast elevenFiveCubeSeedShape0 elevenFiveCubeSeedFix0_2 225 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFiveCubeSeedShape0 elevenFiveCubeSeedFix0_2 225 q) elevenFiveCubeSeedWires0_2_1 elevenFiveCubeSeedWires0_2Suffix2 elevenFiveCubeSeedOrbitOK0_2_1 elevenFiveCubeSeedOrbitOK0_2Suffix2
private theorem elevenFiveCubeSeedOrbitOK0_2Suffix0 : ∀ q∈elevenFiveCubeSeedWires0_2Suffix0, orbitChoiceFast elevenFiveCubeSeedShape0 elevenFiveCubeSeedFix0_2 225 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFiveCubeSeedShape0 elevenFiveCubeSeedFix0_2 225 q) elevenFiveCubeSeedWires0_2_0 elevenFiveCubeSeedWires0_2Suffix1 elevenFiveCubeSeedOrbitOK0_2_0 elevenFiveCubeSeedOrbitOK0_2Suffix1

theorem elevenFiveCubeSeedOrbitOK0_2 : ∀ q∈elevenFiveCubeSeedWires0_2, orbitChoiceValid elevenFiveCubeSeedShape0 elevenFiveCubeSeedFix0_2 225 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFiveCubeSeedShape0 elevenFiveCubeSeedFix0_2 225 q (by decide +kernel) (elevenFiveCubeSeedOrbitOK0_2Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
