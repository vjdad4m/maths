import CardinalityElevenFourSeedTree43Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourSeedOrbitOK43_25_0 : ∀ q∈elevenFourSeedWires43_25_0, orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_25 176 q := by decide +kernel
private theorem elevenFourSeedOrbitOK43_25_1 : ∀ q∈elevenFourSeedWires43_25_1, orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_25 176 q := by decide +kernel
private theorem elevenFourSeedOrbitOK43_25Suffix0 : ∀ q∈elevenFourSeedWires43_25Suffix0, orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_25 176 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_25 176 q) elevenFourSeedWires43_25_0 elevenFourSeedWires43_25_1 elevenFourSeedOrbitOK43_25_0 elevenFourSeedOrbitOK43_25_1

theorem elevenFourSeedOrbitOK43_25 : ∀ q∈elevenFourSeedWires43_25, orbitChoiceValid elevenFourSeedShape43 elevenFourSeedFix43_25 176 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourSeedShape43 elevenFourSeedFix43_25 176 q (by decide +kernel) (elevenFourSeedOrbitOK43_25Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
