import CardinalityElevenFourSeedTree43Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourSeedOrbitOK43_3_0 : ∀ q∈elevenFourSeedWires43_3_0, orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_3 51 q := by decide +kernel
private theorem elevenFourSeedOrbitOK43_3_1 : ∀ q∈elevenFourSeedWires43_3_1, orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_3 51 q := by decide +kernel
private theorem elevenFourSeedOrbitOK43_3_2 : ∀ q∈elevenFourSeedWires43_3_2, orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_3 51 q := by decide +kernel
private theorem elevenFourSeedOrbitOK43_3_3 : ∀ q∈elevenFourSeedWires43_3_3, orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_3 51 q := by decide +kernel
private theorem elevenFourSeedOrbitOK43_3_4 : ∀ q∈elevenFourSeedWires43_3_4, orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_3 51 q := by decide +kernel
private theorem elevenFourSeedOrbitOK43_3_5 : ∀ q∈elevenFourSeedWires43_3_5, orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_3 51 q := by decide +kernel
private theorem elevenFourSeedOrbitOK43_3Suffix4 : ∀ q∈elevenFourSeedWires43_3Suffix4, orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_3 51 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_3 51 q) elevenFourSeedWires43_3_4 elevenFourSeedWires43_3_5 elevenFourSeedOrbitOK43_3_4 elevenFourSeedOrbitOK43_3_5
private theorem elevenFourSeedOrbitOK43_3Suffix3 : ∀ q∈elevenFourSeedWires43_3Suffix3, orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_3 51 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_3 51 q) elevenFourSeedWires43_3_3 elevenFourSeedWires43_3Suffix4 elevenFourSeedOrbitOK43_3_3 elevenFourSeedOrbitOK43_3Suffix4
private theorem elevenFourSeedOrbitOK43_3Suffix2 : ∀ q∈elevenFourSeedWires43_3Suffix2, orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_3 51 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_3 51 q) elevenFourSeedWires43_3_2 elevenFourSeedWires43_3Suffix3 elevenFourSeedOrbitOK43_3_2 elevenFourSeedOrbitOK43_3Suffix3
private theorem elevenFourSeedOrbitOK43_3Suffix1 : ∀ q∈elevenFourSeedWires43_3Suffix1, orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_3 51 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_3 51 q) elevenFourSeedWires43_3_1 elevenFourSeedWires43_3Suffix2 elevenFourSeedOrbitOK43_3_1 elevenFourSeedOrbitOK43_3Suffix2
private theorem elevenFourSeedOrbitOK43_3Suffix0 : ∀ q∈elevenFourSeedWires43_3Suffix0, orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_3 51 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_3 51 q) elevenFourSeedWires43_3_0 elevenFourSeedWires43_3Suffix1 elevenFourSeedOrbitOK43_3_0 elevenFourSeedOrbitOK43_3Suffix1

theorem elevenFourSeedOrbitOK43_3 : ∀ q∈elevenFourSeedWires43_3, orbitChoiceValid elevenFourSeedShape43 elevenFourSeedFix43_3 51 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourSeedShape43 elevenFourSeedFix43_3 51 q (by decide +kernel) (elevenFourSeedOrbitOK43_3Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
