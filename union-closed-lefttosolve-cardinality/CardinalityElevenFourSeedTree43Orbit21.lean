import CardinalityElevenFourSeedTree43Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourSeedOrbitOK43_21_0 : ∀ q∈elevenFourSeedWires43_21_0, orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_21 404 q := by decide +kernel
private theorem elevenFourSeedOrbitOK43_21_1 : ∀ q∈elevenFourSeedWires43_21_1, orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_21 404 q := by decide +kernel
private theorem elevenFourSeedOrbitOK43_21_2 : ∀ q∈elevenFourSeedWires43_21_2, orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_21 404 q := by decide +kernel
private theorem elevenFourSeedOrbitOK43_21Suffix1 : ∀ q∈elevenFourSeedWires43_21Suffix1, orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_21 404 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_21 404 q) elevenFourSeedWires43_21_1 elevenFourSeedWires43_21_2 elevenFourSeedOrbitOK43_21_1 elevenFourSeedOrbitOK43_21_2
private theorem elevenFourSeedOrbitOK43_21Suffix0 : ∀ q∈elevenFourSeedWires43_21Suffix0, orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_21 404 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_21 404 q) elevenFourSeedWires43_21_0 elevenFourSeedWires43_21Suffix1 elevenFourSeedOrbitOK43_21_0 elevenFourSeedOrbitOK43_21Suffix1

theorem elevenFourSeedOrbitOK43_21 : ∀ q∈elevenFourSeedWires43_21, orbitChoiceValid elevenFourSeedShape43 elevenFourSeedFix43_21 404 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourSeedShape43 elevenFourSeedFix43_21 404 q (by decide +kernel) (elevenFourSeedOrbitOK43_21Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
