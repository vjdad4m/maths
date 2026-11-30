import CardinalityElevenFourSeedTree43Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourSeedOrbitOK43_34_0 : ∀ q∈elevenFourSeedWires43_34_0, orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_34 208 q := by decide +kernel
private theorem elevenFourSeedOrbitOK43_34_1 : ∀ q∈elevenFourSeedWires43_34_1, orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_34 208 q := by decide +kernel
private theorem elevenFourSeedOrbitOK43_34_2 : ∀ q∈elevenFourSeedWires43_34_2, orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_34 208 q := by decide +kernel
private theorem elevenFourSeedOrbitOK43_34Suffix1 : ∀ q∈elevenFourSeedWires43_34Suffix1, orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_34 208 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_34 208 q) elevenFourSeedWires43_34_1 elevenFourSeedWires43_34_2 elevenFourSeedOrbitOK43_34_1 elevenFourSeedOrbitOK43_34_2
private theorem elevenFourSeedOrbitOK43_34Suffix0 : ∀ q∈elevenFourSeedWires43_34Suffix0, orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_34 208 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_34 208 q) elevenFourSeedWires43_34_0 elevenFourSeedWires43_34Suffix1 elevenFourSeedOrbitOK43_34_0 elevenFourSeedOrbitOK43_34Suffix1

theorem elevenFourSeedOrbitOK43_34 : ∀ q∈elevenFourSeedWires43_34, orbitChoiceValid elevenFourSeedShape43 elevenFourSeedFix43_34 208 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourSeedShape43 elevenFourSeedFix43_34 208 q (by decide +kernel) (elevenFourSeedOrbitOK43_34Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
