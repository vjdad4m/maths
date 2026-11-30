import CardinalityElevenFiveCubeSeedTree3Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFiveCubeSeedOrbitOK3_3_0 : ∀ q∈elevenFiveCubeSeedWires3_3_0, orbitChoiceFast elevenFiveCubeSeedShape3 elevenFiveCubeSeedFix3_3 98 q := by decide +kernel
private theorem elevenFiveCubeSeedOrbitOK3_3_1 : ∀ q∈elevenFiveCubeSeedWires3_3_1, orbitChoiceFast elevenFiveCubeSeedShape3 elevenFiveCubeSeedFix3_3 98 q := by decide +kernel
private theorem elevenFiveCubeSeedOrbitOK3_3Suffix0 : ∀ q∈elevenFiveCubeSeedWires3_3Suffix0, orbitChoiceFast elevenFiveCubeSeedShape3 elevenFiveCubeSeedFix3_3 98 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFiveCubeSeedShape3 elevenFiveCubeSeedFix3_3 98 q) elevenFiveCubeSeedWires3_3_0 elevenFiveCubeSeedWires3_3_1 elevenFiveCubeSeedOrbitOK3_3_0 elevenFiveCubeSeedOrbitOK3_3_1

theorem elevenFiveCubeSeedOrbitOK3_3 : ∀ q∈elevenFiveCubeSeedWires3_3, orbitChoiceValid elevenFiveCubeSeedShape3 elevenFiveCubeSeedFix3_3 98 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFiveCubeSeedShape3 elevenFiveCubeSeedFix3_3 98 q (by decide +kernel) (elevenFiveCubeSeedOrbitOK3_3Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
