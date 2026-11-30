import CardinalityElevenFourSeedTree43Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourSeedOrbitOK43_5_0 : ∀ q∈elevenFourSeedWires43_5_0, orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_5 112 q := by decide +kernel
private theorem elevenFourSeedOrbitOK43_5_1 : ∀ q∈elevenFourSeedWires43_5_1, orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_5 112 q := by decide +kernel
private theorem elevenFourSeedOrbitOK43_5_2 : ∀ q∈elevenFourSeedWires43_5_2, orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_5 112 q := by decide +kernel
private theorem elevenFourSeedOrbitOK43_5_3 : ∀ q∈elevenFourSeedWires43_5_3, orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_5 112 q := by decide +kernel
private theorem elevenFourSeedOrbitOK43_5_4 : ∀ q∈elevenFourSeedWires43_5_4, orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_5 112 q := by decide +kernel
private theorem elevenFourSeedOrbitOK43_5Suffix3 : ∀ q∈elevenFourSeedWires43_5Suffix3, orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_5 112 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_5 112 q) elevenFourSeedWires43_5_3 elevenFourSeedWires43_5_4 elevenFourSeedOrbitOK43_5_3 elevenFourSeedOrbitOK43_5_4
private theorem elevenFourSeedOrbitOK43_5Suffix2 : ∀ q∈elevenFourSeedWires43_5Suffix2, orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_5 112 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_5 112 q) elevenFourSeedWires43_5_2 elevenFourSeedWires43_5Suffix3 elevenFourSeedOrbitOK43_5_2 elevenFourSeedOrbitOK43_5Suffix3
private theorem elevenFourSeedOrbitOK43_5Suffix1 : ∀ q∈elevenFourSeedWires43_5Suffix1, orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_5 112 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_5 112 q) elevenFourSeedWires43_5_1 elevenFourSeedWires43_5Suffix2 elevenFourSeedOrbitOK43_5_1 elevenFourSeedOrbitOK43_5Suffix2
private theorem elevenFourSeedOrbitOK43_5Suffix0 : ∀ q∈elevenFourSeedWires43_5Suffix0, orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_5 112 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_5 112 q) elevenFourSeedWires43_5_0 elevenFourSeedWires43_5Suffix1 elevenFourSeedOrbitOK43_5_0 elevenFourSeedOrbitOK43_5Suffix1

theorem elevenFourSeedOrbitOK43_5 : ∀ q∈elevenFourSeedWires43_5, orbitChoiceValid elevenFourSeedShape43 elevenFourSeedFix43_5 112 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourSeedShape43 elevenFourSeedFix43_5 112 q (by decide +kernel) (elevenFourSeedOrbitOK43_5Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
