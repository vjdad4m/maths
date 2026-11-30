import CardinalityElevenFourSeedTree43Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourSeedOrbitOK43_6_0 : ∀ q∈elevenFourSeedWires43_6_0, orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_6 240 q := by decide +kernel
private theorem elevenFourSeedOrbitOK43_6_1 : ∀ q∈elevenFourSeedWires43_6_1, orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_6 240 q := by decide +kernel
private theorem elevenFourSeedOrbitOK43_6_2 : ∀ q∈elevenFourSeedWires43_6_2, orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_6 240 q := by decide +kernel
private theorem elevenFourSeedOrbitOK43_6_3 : ∀ q∈elevenFourSeedWires43_6_3, orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_6 240 q := by decide +kernel
private theorem elevenFourSeedOrbitOK43_6_4 : ∀ q∈elevenFourSeedWires43_6_4, orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_6 240 q := by decide +kernel
private theorem elevenFourSeedOrbitOK43_6Suffix3 : ∀ q∈elevenFourSeedWires43_6Suffix3, orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_6 240 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_6 240 q) elevenFourSeedWires43_6_3 elevenFourSeedWires43_6_4 elevenFourSeedOrbitOK43_6_3 elevenFourSeedOrbitOK43_6_4
private theorem elevenFourSeedOrbitOK43_6Suffix2 : ∀ q∈elevenFourSeedWires43_6Suffix2, orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_6 240 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_6 240 q) elevenFourSeedWires43_6_2 elevenFourSeedWires43_6Suffix3 elevenFourSeedOrbitOK43_6_2 elevenFourSeedOrbitOK43_6Suffix3
private theorem elevenFourSeedOrbitOK43_6Suffix1 : ∀ q∈elevenFourSeedWires43_6Suffix1, orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_6 240 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_6 240 q) elevenFourSeedWires43_6_1 elevenFourSeedWires43_6Suffix2 elevenFourSeedOrbitOK43_6_1 elevenFourSeedOrbitOK43_6Suffix2
private theorem elevenFourSeedOrbitOK43_6Suffix0 : ∀ q∈elevenFourSeedWires43_6Suffix0, orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_6 240 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_6 240 q) elevenFourSeedWires43_6_0 elevenFourSeedWires43_6Suffix1 elevenFourSeedOrbitOK43_6_0 elevenFourSeedOrbitOK43_6Suffix1

theorem elevenFourSeedOrbitOK43_6 : ∀ q∈elevenFourSeedWires43_6, orbitChoiceValid elevenFourSeedShape43 elevenFourSeedFix43_6 240 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourSeedShape43 elevenFourSeedFix43_6 240 q (by decide +kernel) (elevenFourSeedOrbitOK43_6Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
