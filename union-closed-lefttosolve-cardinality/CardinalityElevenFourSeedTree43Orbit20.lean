import CardinalityElevenFourSeedTree43Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourSeedOrbitOK43_20_0 : ∀ q∈elevenFourSeedWires43_20_0, orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_20 400 q := by decide +kernel
private theorem elevenFourSeedOrbitOK43_20_1 : ∀ q∈elevenFourSeedWires43_20_1, orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_20 400 q := by decide +kernel
private theorem elevenFourSeedOrbitOK43_20_2 : ∀ q∈elevenFourSeedWires43_20_2, orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_20 400 q := by decide +kernel
private theorem elevenFourSeedOrbitOK43_20Suffix1 : ∀ q∈elevenFourSeedWires43_20Suffix1, orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_20 400 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_20 400 q) elevenFourSeedWires43_20_1 elevenFourSeedWires43_20_2 elevenFourSeedOrbitOK43_20_1 elevenFourSeedOrbitOK43_20_2
private theorem elevenFourSeedOrbitOK43_20Suffix0 : ∀ q∈elevenFourSeedWires43_20Suffix0, orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_20 400 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_20 400 q) elevenFourSeedWires43_20_0 elevenFourSeedWires43_20Suffix1 elevenFourSeedOrbitOK43_20_0 elevenFourSeedOrbitOK43_20Suffix1

theorem elevenFourSeedOrbitOK43_20 : ∀ q∈elevenFourSeedWires43_20, orbitChoiceValid elevenFourSeedShape43 elevenFourSeedFix43_20 400 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourSeedShape43 elevenFourSeedFix43_20 400 q (by decide +kernel) (elevenFourSeedOrbitOK43_20Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
