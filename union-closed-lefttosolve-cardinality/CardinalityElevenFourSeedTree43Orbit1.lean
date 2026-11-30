import CardinalityElevenFourSeedTree43Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourSeedOrbitOK43_1_0 : ∀ q∈elevenFourSeedWires43_1_0, orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_1 50 q := by decide +kernel
private theorem elevenFourSeedOrbitOK43_1_1 : ∀ q∈elevenFourSeedWires43_1_1, orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_1 50 q := by decide +kernel
private theorem elevenFourSeedOrbitOK43_1_2 : ∀ q∈elevenFourSeedWires43_1_2, orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_1 50 q := by decide +kernel
private theorem elevenFourSeedOrbitOK43_1_3 : ∀ q∈elevenFourSeedWires43_1_3, orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_1 50 q := by decide +kernel
private theorem elevenFourSeedOrbitOK43_1_4 : ∀ q∈elevenFourSeedWires43_1_4, orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_1 50 q := by decide +kernel
private theorem elevenFourSeedOrbitOK43_1_5 : ∀ q∈elevenFourSeedWires43_1_5, orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_1 50 q := by decide +kernel
private theorem elevenFourSeedOrbitOK43_1Suffix4 : ∀ q∈elevenFourSeedWires43_1Suffix4, orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_1 50 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_1 50 q) elevenFourSeedWires43_1_4 elevenFourSeedWires43_1_5 elevenFourSeedOrbitOK43_1_4 elevenFourSeedOrbitOK43_1_5
private theorem elevenFourSeedOrbitOK43_1Suffix3 : ∀ q∈elevenFourSeedWires43_1Suffix3, orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_1 50 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_1 50 q) elevenFourSeedWires43_1_3 elevenFourSeedWires43_1Suffix4 elevenFourSeedOrbitOK43_1_3 elevenFourSeedOrbitOK43_1Suffix4
private theorem elevenFourSeedOrbitOK43_1Suffix2 : ∀ q∈elevenFourSeedWires43_1Suffix2, orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_1 50 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_1 50 q) elevenFourSeedWires43_1_2 elevenFourSeedWires43_1Suffix3 elevenFourSeedOrbitOK43_1_2 elevenFourSeedOrbitOK43_1Suffix3
private theorem elevenFourSeedOrbitOK43_1Suffix1 : ∀ q∈elevenFourSeedWires43_1Suffix1, orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_1 50 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_1 50 q) elevenFourSeedWires43_1_1 elevenFourSeedWires43_1Suffix2 elevenFourSeedOrbitOK43_1_1 elevenFourSeedOrbitOK43_1Suffix2
private theorem elevenFourSeedOrbitOK43_1Suffix0 : ∀ q∈elevenFourSeedWires43_1Suffix0, orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_1 50 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_1 50 q) elevenFourSeedWires43_1_0 elevenFourSeedWires43_1Suffix1 elevenFourSeedOrbitOK43_1_0 elevenFourSeedOrbitOK43_1Suffix1

theorem elevenFourSeedOrbitOK43_1 : ∀ q∈elevenFourSeedWires43_1, orbitChoiceValid elevenFourSeedShape43 elevenFourSeedFix43_1 50 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourSeedShape43 elevenFourSeedFix43_1 50 q (by decide +kernel) (elevenFourSeedOrbitOK43_1Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
