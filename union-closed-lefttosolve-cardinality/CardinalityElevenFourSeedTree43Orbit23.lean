import CardinalityElevenFourSeedTree43Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourSeedOrbitOK43_23_0 : ∀ q∈elevenFourSeedWires43_23_0, orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_23 432 q := by decide +kernel
private theorem elevenFourSeedOrbitOK43_23_1 : ∀ q∈elevenFourSeedWires43_23_1, orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_23 432 q := by decide +kernel
private theorem elevenFourSeedOrbitOK43_23_2 : ∀ q∈elevenFourSeedWires43_23_2, orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_23 432 q := by decide +kernel
private theorem elevenFourSeedOrbitOK43_23Suffix1 : ∀ q∈elevenFourSeedWires43_23Suffix1, orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_23 432 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_23 432 q) elevenFourSeedWires43_23_1 elevenFourSeedWires43_23_2 elevenFourSeedOrbitOK43_23_1 elevenFourSeedOrbitOK43_23_2
private theorem elevenFourSeedOrbitOK43_23Suffix0 : ∀ q∈elevenFourSeedWires43_23Suffix0, orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_23 432 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_23 432 q) elevenFourSeedWires43_23_0 elevenFourSeedWires43_23Suffix1 elevenFourSeedOrbitOK43_23_0 elevenFourSeedOrbitOK43_23Suffix1

theorem elevenFourSeedOrbitOK43_23 : ∀ q∈elevenFourSeedWires43_23, orbitChoiceValid elevenFourSeedShape43 elevenFourSeedFix43_23 432 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourSeedShape43 elevenFourSeedFix43_23 432 q (by decide +kernel) (elevenFourSeedOrbitOK43_23Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
