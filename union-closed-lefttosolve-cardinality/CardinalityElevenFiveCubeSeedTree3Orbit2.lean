import CardinalityElevenFiveCubeSeedTree3Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFiveCubeSeedOrbitOK3_2_0 : ∀ q∈elevenFiveCubeSeedWires3_2_0, orbitChoiceFast elevenFiveCubeSeedShape3 elevenFiveCubeSeedFix3_2 226 q := by decide +kernel
private theorem elevenFiveCubeSeedOrbitOK3_2_1 : ∀ q∈elevenFiveCubeSeedWires3_2_1, orbitChoiceFast elevenFiveCubeSeedShape3 elevenFiveCubeSeedFix3_2 226 q := by decide +kernel
private theorem elevenFiveCubeSeedOrbitOK3_2_2 : ∀ q∈elevenFiveCubeSeedWires3_2_2, orbitChoiceFast elevenFiveCubeSeedShape3 elevenFiveCubeSeedFix3_2 226 q := by decide +kernel
private theorem elevenFiveCubeSeedOrbitOK3_2Suffix1 : ∀ q∈elevenFiveCubeSeedWires3_2Suffix1, orbitChoiceFast elevenFiveCubeSeedShape3 elevenFiveCubeSeedFix3_2 226 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFiveCubeSeedShape3 elevenFiveCubeSeedFix3_2 226 q) elevenFiveCubeSeedWires3_2_1 elevenFiveCubeSeedWires3_2_2 elevenFiveCubeSeedOrbitOK3_2_1 elevenFiveCubeSeedOrbitOK3_2_2
private theorem elevenFiveCubeSeedOrbitOK3_2Suffix0 : ∀ q∈elevenFiveCubeSeedWires3_2Suffix0, orbitChoiceFast elevenFiveCubeSeedShape3 elevenFiveCubeSeedFix3_2 226 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFiveCubeSeedShape3 elevenFiveCubeSeedFix3_2 226 q) elevenFiveCubeSeedWires3_2_0 elevenFiveCubeSeedWires3_2Suffix1 elevenFiveCubeSeedOrbitOK3_2_0 elevenFiveCubeSeedOrbitOK3_2Suffix1

theorem elevenFiveCubeSeedOrbitOK3_2 : ∀ q∈elevenFiveCubeSeedWires3_2, orbitChoiceValid elevenFiveCubeSeedShape3 elevenFiveCubeSeedFix3_2 226 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFiveCubeSeedShape3 elevenFiveCubeSeedFix3_2 226 q (by decide +kernel) (elevenFiveCubeSeedOrbitOK3_2Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
