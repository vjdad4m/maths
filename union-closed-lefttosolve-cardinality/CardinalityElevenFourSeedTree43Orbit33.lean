import CardinalityElevenFourSeedTree43Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourSeedOrbitOK43_33_0 : ∀ q∈elevenFourSeedWires43_33_0, orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_33 464 q := by decide +kernel
private theorem elevenFourSeedOrbitOK43_33_1 : ∀ q∈elevenFourSeedWires43_33_1, orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_33 464 q := by decide +kernel
private theorem elevenFourSeedOrbitOK43_33_2 : ∀ q∈elevenFourSeedWires43_33_2, orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_33 464 q := by decide +kernel
private theorem elevenFourSeedOrbitOK43_33Suffix1 : ∀ q∈elevenFourSeedWires43_33Suffix1, orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_33 464 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_33 464 q) elevenFourSeedWires43_33_1 elevenFourSeedWires43_33_2 elevenFourSeedOrbitOK43_33_1 elevenFourSeedOrbitOK43_33_2
private theorem elevenFourSeedOrbitOK43_33Suffix0 : ∀ q∈elevenFourSeedWires43_33Suffix0, orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_33 464 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_33 464 q) elevenFourSeedWires43_33_0 elevenFourSeedWires43_33Suffix1 elevenFourSeedOrbitOK43_33_0 elevenFourSeedOrbitOK43_33Suffix1

theorem elevenFourSeedOrbitOK43_33 : ∀ q∈elevenFourSeedWires43_33, orbitChoiceValid elevenFourSeedShape43 elevenFourSeedFix43_33 464 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourSeedShape43 elevenFourSeedFix43_33 464 q (by decide +kernel) (elevenFourSeedOrbitOK43_33Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
