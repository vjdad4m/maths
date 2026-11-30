import CardinalityElevenFiveCubeSeedTree3Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFiveCubeSeedOrbitOK3_1_0 : ∀ q∈elevenFiveCubeSeedWires3_1_0, orbitChoiceFast elevenFiveCubeSeedShape3 elevenFiveCubeSeedFix3_1 224 q := by decide +kernel
private theorem elevenFiveCubeSeedOrbitOK3_1_1 : ∀ q∈elevenFiveCubeSeedWires3_1_1, orbitChoiceFast elevenFiveCubeSeedShape3 elevenFiveCubeSeedFix3_1 224 q := by decide +kernel
private theorem elevenFiveCubeSeedOrbitOK3_1_2 : ∀ q∈elevenFiveCubeSeedWires3_1_2, orbitChoiceFast elevenFiveCubeSeedShape3 elevenFiveCubeSeedFix3_1 224 q := by decide +kernel
private theorem elevenFiveCubeSeedOrbitOK3_1Suffix1 : ∀ q∈elevenFiveCubeSeedWires3_1Suffix1, orbitChoiceFast elevenFiveCubeSeedShape3 elevenFiveCubeSeedFix3_1 224 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFiveCubeSeedShape3 elevenFiveCubeSeedFix3_1 224 q) elevenFiveCubeSeedWires3_1_1 elevenFiveCubeSeedWires3_1_2 elevenFiveCubeSeedOrbitOK3_1_1 elevenFiveCubeSeedOrbitOK3_1_2
private theorem elevenFiveCubeSeedOrbitOK3_1Suffix0 : ∀ q∈elevenFiveCubeSeedWires3_1Suffix0, orbitChoiceFast elevenFiveCubeSeedShape3 elevenFiveCubeSeedFix3_1 224 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFiveCubeSeedShape3 elevenFiveCubeSeedFix3_1 224 q) elevenFiveCubeSeedWires3_1_0 elevenFiveCubeSeedWires3_1Suffix1 elevenFiveCubeSeedOrbitOK3_1_0 elevenFiveCubeSeedOrbitOK3_1Suffix1

theorem elevenFiveCubeSeedOrbitOK3_1 : ∀ q∈elevenFiveCubeSeedWires3_1, orbitChoiceValid elevenFiveCubeSeedShape3 elevenFiveCubeSeedFix3_1 224 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFiveCubeSeedShape3 elevenFiveCubeSeedFix3_1 224 q (by decide +kernel) (elevenFiveCubeSeedOrbitOK3_1Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
