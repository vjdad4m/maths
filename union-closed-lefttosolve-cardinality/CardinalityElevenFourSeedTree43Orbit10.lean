import CardinalityElevenFourSeedTree43Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourSeedOrbitOK43_10_0 : ∀ q∈elevenFourSeedWires43_10_0, orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_10 400 q := by decide +kernel
private theorem elevenFourSeedOrbitOK43_10_1 : ∀ q∈elevenFourSeedWires43_10_1, orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_10 400 q := by decide +kernel
private theorem elevenFourSeedOrbitOK43_10_2 : ∀ q∈elevenFourSeedWires43_10_2, orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_10 400 q := by decide +kernel
private theorem elevenFourSeedOrbitOK43_10Suffix1 : ∀ q∈elevenFourSeedWires43_10Suffix1, orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_10 400 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_10 400 q) elevenFourSeedWires43_10_1 elevenFourSeedWires43_10_2 elevenFourSeedOrbitOK43_10_1 elevenFourSeedOrbitOK43_10_2
private theorem elevenFourSeedOrbitOK43_10Suffix0 : ∀ q∈elevenFourSeedWires43_10Suffix0, orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_10 400 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_10 400 q) elevenFourSeedWires43_10_0 elevenFourSeedWires43_10Suffix1 elevenFourSeedOrbitOK43_10_0 elevenFourSeedOrbitOK43_10Suffix1

theorem elevenFourSeedOrbitOK43_10 : ∀ q∈elevenFourSeedWires43_10, orbitChoiceValid elevenFourSeedShape43 elevenFourSeedFix43_10 400 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourSeedShape43 elevenFourSeedFix43_10 400 q (by decide +kernel) (elevenFourSeedOrbitOK43_10Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
