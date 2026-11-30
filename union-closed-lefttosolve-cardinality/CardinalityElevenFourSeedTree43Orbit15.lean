import CardinalityElevenFourSeedTree43Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourSeedOrbitOK43_15_0 : ∀ q∈elevenFourSeedWires43_15_0, orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_15 208 q := by decide +kernel
private theorem elevenFourSeedOrbitOK43_15_1 : ∀ q∈elevenFourSeedWires43_15_1, orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_15 208 q := by decide +kernel
private theorem elevenFourSeedOrbitOK43_15_2 : ∀ q∈elevenFourSeedWires43_15_2, orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_15 208 q := by decide +kernel
private theorem elevenFourSeedOrbitOK43_15Suffix1 : ∀ q∈elevenFourSeedWires43_15Suffix1, orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_15 208 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_15 208 q) elevenFourSeedWires43_15_1 elevenFourSeedWires43_15_2 elevenFourSeedOrbitOK43_15_1 elevenFourSeedOrbitOK43_15_2
private theorem elevenFourSeedOrbitOK43_15Suffix0 : ∀ q∈elevenFourSeedWires43_15Suffix0, orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_15 208 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_15 208 q) elevenFourSeedWires43_15_0 elevenFourSeedWires43_15Suffix1 elevenFourSeedOrbitOK43_15_0 elevenFourSeedOrbitOK43_15Suffix1

theorem elevenFourSeedOrbitOK43_15 : ∀ q∈elevenFourSeedWires43_15, orbitChoiceValid elevenFourSeedShape43 elevenFourSeedFix43_15 208 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourSeedShape43 elevenFourSeedFix43_15 208 q (by decide +kernel) (elevenFourSeedOrbitOK43_15Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
