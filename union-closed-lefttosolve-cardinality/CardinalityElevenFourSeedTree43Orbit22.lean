import CardinalityElevenFourSeedTree43Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourSeedOrbitOK43_22_0 : ∀ q∈elevenFourSeedWires43_22_0, orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_22 405 q := by decide +kernel
private theorem elevenFourSeedOrbitOK43_22_1 : ∀ q∈elevenFourSeedWires43_22_1, orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_22 405 q := by decide +kernel
private theorem elevenFourSeedOrbitOK43_22_2 : ∀ q∈elevenFourSeedWires43_22_2, orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_22 405 q := by decide +kernel
private theorem elevenFourSeedOrbitOK43_22Suffix1 : ∀ q∈elevenFourSeedWires43_22Suffix1, orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_22 405 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_22 405 q) elevenFourSeedWires43_22_1 elevenFourSeedWires43_22_2 elevenFourSeedOrbitOK43_22_1 elevenFourSeedOrbitOK43_22_2
private theorem elevenFourSeedOrbitOK43_22Suffix0 : ∀ q∈elevenFourSeedWires43_22Suffix0, orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_22 405 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_22 405 q) elevenFourSeedWires43_22_0 elevenFourSeedWires43_22Suffix1 elevenFourSeedOrbitOK43_22_0 elevenFourSeedOrbitOK43_22Suffix1

theorem elevenFourSeedOrbitOK43_22 : ∀ q∈elevenFourSeedWires43_22, orbitChoiceValid elevenFourSeedShape43 elevenFourSeedFix43_22 405 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourSeedShape43 elevenFourSeedFix43_22 405 q (by decide +kernel) (elevenFourSeedOrbitOK43_22Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
