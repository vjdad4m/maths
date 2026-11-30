import CardinalityElevenFiveCubeSeedTree5Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFiveCubeSeedOrbitOK5_2_0 : ∀ q∈elevenFiveCubeSeedWires5_2_0, orbitChoiceFast elevenFiveCubeSeedShape5 elevenFiveCubeSeedFix5_2 107 q := by decide +kernel
private theorem elevenFiveCubeSeedOrbitOK5_2_1 : ∀ q∈elevenFiveCubeSeedWires5_2_1, orbitChoiceFast elevenFiveCubeSeedShape5 elevenFiveCubeSeedFix5_2 107 q := by decide +kernel
private theorem elevenFiveCubeSeedOrbitOK5_2_2 : ∀ q∈elevenFiveCubeSeedWires5_2_2, orbitChoiceFast elevenFiveCubeSeedShape5 elevenFiveCubeSeedFix5_2 107 q := by decide +kernel
private theorem elevenFiveCubeSeedOrbitOK5_2_3 : ∀ q∈elevenFiveCubeSeedWires5_2_3, orbitChoiceFast elevenFiveCubeSeedShape5 elevenFiveCubeSeedFix5_2 107 q := by decide +kernel
private theorem elevenFiveCubeSeedOrbitOK5_2_4 : ∀ q∈elevenFiveCubeSeedWires5_2_4, orbitChoiceFast elevenFiveCubeSeedShape5 elevenFiveCubeSeedFix5_2 107 q := by decide +kernel
private theorem elevenFiveCubeSeedOrbitOK5_2_5 : ∀ q∈elevenFiveCubeSeedWires5_2_5, orbitChoiceFast elevenFiveCubeSeedShape5 elevenFiveCubeSeedFix5_2 107 q := by decide +kernel
private theorem elevenFiveCubeSeedOrbitOK5_2Suffix4 : ∀ q∈elevenFiveCubeSeedWires5_2Suffix4, orbitChoiceFast elevenFiveCubeSeedShape5 elevenFiveCubeSeedFix5_2 107 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFiveCubeSeedShape5 elevenFiveCubeSeedFix5_2 107 q) elevenFiveCubeSeedWires5_2_4 elevenFiveCubeSeedWires5_2_5 elevenFiveCubeSeedOrbitOK5_2_4 elevenFiveCubeSeedOrbitOK5_2_5
private theorem elevenFiveCubeSeedOrbitOK5_2Suffix3 : ∀ q∈elevenFiveCubeSeedWires5_2Suffix3, orbitChoiceFast elevenFiveCubeSeedShape5 elevenFiveCubeSeedFix5_2 107 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFiveCubeSeedShape5 elevenFiveCubeSeedFix5_2 107 q) elevenFiveCubeSeedWires5_2_3 elevenFiveCubeSeedWires5_2Suffix4 elevenFiveCubeSeedOrbitOK5_2_3 elevenFiveCubeSeedOrbitOK5_2Suffix4
private theorem elevenFiveCubeSeedOrbitOK5_2Suffix2 : ∀ q∈elevenFiveCubeSeedWires5_2Suffix2, orbitChoiceFast elevenFiveCubeSeedShape5 elevenFiveCubeSeedFix5_2 107 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFiveCubeSeedShape5 elevenFiveCubeSeedFix5_2 107 q) elevenFiveCubeSeedWires5_2_2 elevenFiveCubeSeedWires5_2Suffix3 elevenFiveCubeSeedOrbitOK5_2_2 elevenFiveCubeSeedOrbitOK5_2Suffix3
private theorem elevenFiveCubeSeedOrbitOK5_2Suffix1 : ∀ q∈elevenFiveCubeSeedWires5_2Suffix1, orbitChoiceFast elevenFiveCubeSeedShape5 elevenFiveCubeSeedFix5_2 107 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFiveCubeSeedShape5 elevenFiveCubeSeedFix5_2 107 q) elevenFiveCubeSeedWires5_2_1 elevenFiveCubeSeedWires5_2Suffix2 elevenFiveCubeSeedOrbitOK5_2_1 elevenFiveCubeSeedOrbitOK5_2Suffix2
private theorem elevenFiveCubeSeedOrbitOK5_2Suffix0 : ∀ q∈elevenFiveCubeSeedWires5_2Suffix0, orbitChoiceFast elevenFiveCubeSeedShape5 elevenFiveCubeSeedFix5_2 107 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFiveCubeSeedShape5 elevenFiveCubeSeedFix5_2 107 q) elevenFiveCubeSeedWires5_2_0 elevenFiveCubeSeedWires5_2Suffix1 elevenFiveCubeSeedOrbitOK5_2_0 elevenFiveCubeSeedOrbitOK5_2Suffix1

theorem elevenFiveCubeSeedOrbitOK5_2 : ∀ q∈elevenFiveCubeSeedWires5_2, orbitChoiceValid elevenFiveCubeSeedShape5 elevenFiveCubeSeedFix5_2 107 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFiveCubeSeedShape5 elevenFiveCubeSeedFix5_2 107 q (by decide +kernel) (elevenFiveCubeSeedOrbitOK5_2Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
