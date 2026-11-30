import CardinalityElevenFourSeedTree43Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourSeedOrbitOK43_11_0 : ∀ q∈elevenFourSeedWires43_11_0, orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_11 432 q := by decide +kernel
private theorem elevenFourSeedOrbitOK43_11_1 : ∀ q∈elevenFourSeedWires43_11_1, orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_11 432 q := by decide +kernel
private theorem elevenFourSeedOrbitOK43_11_2 : ∀ q∈elevenFourSeedWires43_11_2, orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_11 432 q := by decide +kernel
private theorem elevenFourSeedOrbitOK43_11Suffix1 : ∀ q∈elevenFourSeedWires43_11Suffix1, orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_11 432 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_11 432 q) elevenFourSeedWires43_11_1 elevenFourSeedWires43_11_2 elevenFourSeedOrbitOK43_11_1 elevenFourSeedOrbitOK43_11_2
private theorem elevenFourSeedOrbitOK43_11Suffix0 : ∀ q∈elevenFourSeedWires43_11Suffix0, orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_11 432 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_11 432 q) elevenFourSeedWires43_11_0 elevenFourSeedWires43_11Suffix1 elevenFourSeedOrbitOK43_11_0 elevenFourSeedOrbitOK43_11Suffix1

theorem elevenFourSeedOrbitOK43_11 : ∀ q∈elevenFourSeedWires43_11, orbitChoiceValid elevenFourSeedShape43 elevenFourSeedFix43_11 432 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourSeedShape43 elevenFourSeedFix43_11 432 q (by decide +kernel) (elevenFourSeedOrbitOK43_11Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
