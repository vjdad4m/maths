import CardinalityElevenFourSeedTree43Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourSeedOrbitOK43_16_0 : ∀ q∈elevenFourSeedWires43_16_0, orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_16 464 q := by decide +kernel
private theorem elevenFourSeedOrbitOK43_16_1 : ∀ q∈elevenFourSeedWires43_16_1, orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_16 464 q := by decide +kernel
private theorem elevenFourSeedOrbitOK43_16_2 : ∀ q∈elevenFourSeedWires43_16_2, orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_16 464 q := by decide +kernel
private theorem elevenFourSeedOrbitOK43_16Suffix1 : ∀ q∈elevenFourSeedWires43_16Suffix1, orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_16 464 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_16 464 q) elevenFourSeedWires43_16_1 elevenFourSeedWires43_16_2 elevenFourSeedOrbitOK43_16_1 elevenFourSeedOrbitOK43_16_2
private theorem elevenFourSeedOrbitOK43_16Suffix0 : ∀ q∈elevenFourSeedWires43_16Suffix0, orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_16 464 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_16 464 q) elevenFourSeedWires43_16_0 elevenFourSeedWires43_16Suffix1 elevenFourSeedOrbitOK43_16_0 elevenFourSeedOrbitOK43_16Suffix1

theorem elevenFourSeedOrbitOK43_16 : ∀ q∈elevenFourSeedWires43_16, orbitChoiceValid elevenFourSeedShape43 elevenFourSeedFix43_16 464 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourSeedShape43 elevenFourSeedFix43_16 464 q (by decide +kernel) (elevenFourSeedOrbitOK43_16Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
