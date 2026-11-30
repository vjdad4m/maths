import CardinalityElevenFiveCubeSeedTree3Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFiveCubeSeedOrbitOK3_5_0 : ∀ q∈elevenFiveCubeSeedWires3_5_0, orbitChoiceFast elevenFiveCubeSeedShape3 elevenFiveCubeSeedFix3_5 97 q := by decide +kernel
private theorem elevenFiveCubeSeedOrbitOK3_5_1 : ∀ q∈elevenFiveCubeSeedWires3_5_1, orbitChoiceFast elevenFiveCubeSeedShape3 elevenFiveCubeSeedFix3_5 97 q := by decide +kernel
private theorem elevenFiveCubeSeedOrbitOK3_5Suffix0 : ∀ q∈elevenFiveCubeSeedWires3_5Suffix0, orbitChoiceFast elevenFiveCubeSeedShape3 elevenFiveCubeSeedFix3_5 97 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFiveCubeSeedShape3 elevenFiveCubeSeedFix3_5 97 q) elevenFiveCubeSeedWires3_5_0 elevenFiveCubeSeedWires3_5_1 elevenFiveCubeSeedOrbitOK3_5_0 elevenFiveCubeSeedOrbitOK3_5_1

theorem elevenFiveCubeSeedOrbitOK3_5 : ∀ q∈elevenFiveCubeSeedWires3_5, orbitChoiceValid elevenFiveCubeSeedShape3 elevenFiveCubeSeedFix3_5 97 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFiveCubeSeedShape3 elevenFiveCubeSeedFix3_5 97 q (by decide +kernel) (elevenFiveCubeSeedOrbitOK3_5Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
