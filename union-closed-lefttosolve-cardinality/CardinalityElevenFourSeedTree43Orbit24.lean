import CardinalityElevenFourSeedTree43Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourSeedOrbitOK43_24_0 : ∀ q∈elevenFourSeedWires43_24_0, orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_24 403 q := by decide +kernel
private theorem elevenFourSeedOrbitOK43_24_1 : ∀ q∈elevenFourSeedWires43_24_1, orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_24 403 q := by decide +kernel
private theorem elevenFourSeedOrbitOK43_24_2 : ∀ q∈elevenFourSeedWires43_24_2, orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_24 403 q := by decide +kernel
private theorem elevenFourSeedOrbitOK43_24Suffix1 : ∀ q∈elevenFourSeedWires43_24Suffix1, orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_24 403 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_24 403 q) elevenFourSeedWires43_24_1 elevenFourSeedWires43_24_2 elevenFourSeedOrbitOK43_24_1 elevenFourSeedOrbitOK43_24_2
private theorem elevenFourSeedOrbitOK43_24Suffix0 : ∀ q∈elevenFourSeedWires43_24Suffix0, orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_24 403 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_24 403 q) elevenFourSeedWires43_24_0 elevenFourSeedWires43_24Suffix1 elevenFourSeedOrbitOK43_24_0 elevenFourSeedOrbitOK43_24Suffix1

theorem elevenFourSeedOrbitOK43_24 : ∀ q∈elevenFourSeedWires43_24, orbitChoiceValid elevenFourSeedShape43 elevenFourSeedFix43_24 403 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourSeedShape43 elevenFourSeedFix43_24 403 q (by decide +kernel) (elevenFourSeedOrbitOK43_24Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
