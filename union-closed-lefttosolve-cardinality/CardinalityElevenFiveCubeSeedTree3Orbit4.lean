import CardinalityElevenFiveCubeSeedTree3Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFiveCubeSeedOrbitOK3_4_0 : ∀ q∈elevenFiveCubeSeedWires3_4_0, orbitChoiceFast elevenFiveCubeSeedShape3 elevenFiveCubeSeedFix3_4 225 q := by decide +kernel
private theorem elevenFiveCubeSeedOrbitOK3_4_1 : ∀ q∈elevenFiveCubeSeedWires3_4_1, orbitChoiceFast elevenFiveCubeSeedShape3 elevenFiveCubeSeedFix3_4 225 q := by decide +kernel
private theorem elevenFiveCubeSeedOrbitOK3_4_2 : ∀ q∈elevenFiveCubeSeedWires3_4_2, orbitChoiceFast elevenFiveCubeSeedShape3 elevenFiveCubeSeedFix3_4 225 q := by decide +kernel
private theorem elevenFiveCubeSeedOrbitOK3_4Suffix1 : ∀ q∈elevenFiveCubeSeedWires3_4Suffix1, orbitChoiceFast elevenFiveCubeSeedShape3 elevenFiveCubeSeedFix3_4 225 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFiveCubeSeedShape3 elevenFiveCubeSeedFix3_4 225 q) elevenFiveCubeSeedWires3_4_1 elevenFiveCubeSeedWires3_4_2 elevenFiveCubeSeedOrbitOK3_4_1 elevenFiveCubeSeedOrbitOK3_4_2
private theorem elevenFiveCubeSeedOrbitOK3_4Suffix0 : ∀ q∈elevenFiveCubeSeedWires3_4Suffix0, orbitChoiceFast elevenFiveCubeSeedShape3 elevenFiveCubeSeedFix3_4 225 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFiveCubeSeedShape3 elevenFiveCubeSeedFix3_4 225 q) elevenFiveCubeSeedWires3_4_0 elevenFiveCubeSeedWires3_4Suffix1 elevenFiveCubeSeedOrbitOK3_4_0 elevenFiveCubeSeedOrbitOK3_4Suffix1

theorem elevenFiveCubeSeedOrbitOK3_4 : ∀ q∈elevenFiveCubeSeedWires3_4, orbitChoiceValid elevenFiveCubeSeedShape3 elevenFiveCubeSeedFix3_4 225 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFiveCubeSeedShape3 elevenFiveCubeSeedFix3_4 225 q (by decide +kernel) (elevenFiveCubeSeedOrbitOK3_4Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
