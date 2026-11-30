import CardinalityElevenFiveCubeSeedTree5Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFiveCubeSeedOrbitOK5_1_0 : ∀ q∈elevenFiveCubeSeedWires5_1_0, orbitChoiceFast elevenFiveCubeSeedShape5 elevenFiveCubeSeedFix5_1 99 q := by decide +kernel
private theorem elevenFiveCubeSeedOrbitOK5_1_1 : ∀ q∈elevenFiveCubeSeedWires5_1_1, orbitChoiceFast elevenFiveCubeSeedShape5 elevenFiveCubeSeedFix5_1 99 q := by decide +kernel
private theorem elevenFiveCubeSeedOrbitOK5_1_2 : ∀ q∈elevenFiveCubeSeedWires5_1_2, orbitChoiceFast elevenFiveCubeSeedShape5 elevenFiveCubeSeedFix5_1 99 q := by decide +kernel
private theorem elevenFiveCubeSeedOrbitOK5_1_3 : ∀ q∈elevenFiveCubeSeedWires5_1_3, orbitChoiceFast elevenFiveCubeSeedShape5 elevenFiveCubeSeedFix5_1 99 q := by decide +kernel
private theorem elevenFiveCubeSeedOrbitOK5_1_4 : ∀ q∈elevenFiveCubeSeedWires5_1_4, orbitChoiceFast elevenFiveCubeSeedShape5 elevenFiveCubeSeedFix5_1 99 q := by decide +kernel
private theorem elevenFiveCubeSeedOrbitOK5_1_5 : ∀ q∈elevenFiveCubeSeedWires5_1_5, orbitChoiceFast elevenFiveCubeSeedShape5 elevenFiveCubeSeedFix5_1 99 q := by decide +kernel
private theorem elevenFiveCubeSeedOrbitOK5_1Suffix4 : ∀ q∈elevenFiveCubeSeedWires5_1Suffix4, orbitChoiceFast elevenFiveCubeSeedShape5 elevenFiveCubeSeedFix5_1 99 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFiveCubeSeedShape5 elevenFiveCubeSeedFix5_1 99 q) elevenFiveCubeSeedWires5_1_4 elevenFiveCubeSeedWires5_1_5 elevenFiveCubeSeedOrbitOK5_1_4 elevenFiveCubeSeedOrbitOK5_1_5
private theorem elevenFiveCubeSeedOrbitOK5_1Suffix3 : ∀ q∈elevenFiveCubeSeedWires5_1Suffix3, orbitChoiceFast elevenFiveCubeSeedShape5 elevenFiveCubeSeedFix5_1 99 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFiveCubeSeedShape5 elevenFiveCubeSeedFix5_1 99 q) elevenFiveCubeSeedWires5_1_3 elevenFiveCubeSeedWires5_1Suffix4 elevenFiveCubeSeedOrbitOK5_1_3 elevenFiveCubeSeedOrbitOK5_1Suffix4
private theorem elevenFiveCubeSeedOrbitOK5_1Suffix2 : ∀ q∈elevenFiveCubeSeedWires5_1Suffix2, orbitChoiceFast elevenFiveCubeSeedShape5 elevenFiveCubeSeedFix5_1 99 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFiveCubeSeedShape5 elevenFiveCubeSeedFix5_1 99 q) elevenFiveCubeSeedWires5_1_2 elevenFiveCubeSeedWires5_1Suffix3 elevenFiveCubeSeedOrbitOK5_1_2 elevenFiveCubeSeedOrbitOK5_1Suffix3
private theorem elevenFiveCubeSeedOrbitOK5_1Suffix1 : ∀ q∈elevenFiveCubeSeedWires5_1Suffix1, orbitChoiceFast elevenFiveCubeSeedShape5 elevenFiveCubeSeedFix5_1 99 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFiveCubeSeedShape5 elevenFiveCubeSeedFix5_1 99 q) elevenFiveCubeSeedWires5_1_1 elevenFiveCubeSeedWires5_1Suffix2 elevenFiveCubeSeedOrbitOK5_1_1 elevenFiveCubeSeedOrbitOK5_1Suffix2
private theorem elevenFiveCubeSeedOrbitOK5_1Suffix0 : ∀ q∈elevenFiveCubeSeedWires5_1Suffix0, orbitChoiceFast elevenFiveCubeSeedShape5 elevenFiveCubeSeedFix5_1 99 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFiveCubeSeedShape5 elevenFiveCubeSeedFix5_1 99 q) elevenFiveCubeSeedWires5_1_0 elevenFiveCubeSeedWires5_1Suffix1 elevenFiveCubeSeedOrbitOK5_1_0 elevenFiveCubeSeedOrbitOK5_1Suffix1

theorem elevenFiveCubeSeedOrbitOK5_1 : ∀ q∈elevenFiveCubeSeedWires5_1, orbitChoiceValid elevenFiveCubeSeedShape5 elevenFiveCubeSeedFix5_1 99 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFiveCubeSeedShape5 elevenFiveCubeSeedFix5_1 99 q (by decide +kernel) (elevenFiveCubeSeedOrbitOK5_1Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
