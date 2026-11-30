import CardinalityElevenFourSeedTree43Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourSeedOrbitOK43_2_0 : ∀ q∈elevenFourSeedWires43_2_0, orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_2 114 q := by decide +kernel
private theorem elevenFourSeedOrbitOK43_2_1 : ∀ q∈elevenFourSeedWires43_2_1, orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_2 114 q := by decide +kernel
private theorem elevenFourSeedOrbitOK43_2_2 : ∀ q∈elevenFourSeedWires43_2_2, orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_2 114 q := by decide +kernel
private theorem elevenFourSeedOrbitOK43_2_3 : ∀ q∈elevenFourSeedWires43_2_3, orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_2 114 q := by decide +kernel
private theorem elevenFourSeedOrbitOK43_2_4 : ∀ q∈elevenFourSeedWires43_2_4, orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_2 114 q := by decide +kernel
private theorem elevenFourSeedOrbitOK43_2_5 : ∀ q∈elevenFourSeedWires43_2_5, orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_2 114 q := by decide +kernel
private theorem elevenFourSeedOrbitOK43_2_6 : ∀ q∈elevenFourSeedWires43_2_6, orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_2 114 q := by decide +kernel
private theorem elevenFourSeedOrbitOK43_2_7 : ∀ q∈elevenFourSeedWires43_2_7, orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_2 114 q := by decide +kernel
private theorem elevenFourSeedOrbitOK43_2_8 : ∀ q∈elevenFourSeedWires43_2_8, orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_2 114 q := by decide +kernel
private theorem elevenFourSeedOrbitOK43_2Suffix7 : ∀ q∈elevenFourSeedWires43_2Suffix7, orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_2 114 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_2 114 q) elevenFourSeedWires43_2_7 elevenFourSeedWires43_2_8 elevenFourSeedOrbitOK43_2_7 elevenFourSeedOrbitOK43_2_8
private theorem elevenFourSeedOrbitOK43_2Suffix6 : ∀ q∈elevenFourSeedWires43_2Suffix6, orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_2 114 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_2 114 q) elevenFourSeedWires43_2_6 elevenFourSeedWires43_2Suffix7 elevenFourSeedOrbitOK43_2_6 elevenFourSeedOrbitOK43_2Suffix7
private theorem elevenFourSeedOrbitOK43_2Suffix5 : ∀ q∈elevenFourSeedWires43_2Suffix5, orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_2 114 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_2 114 q) elevenFourSeedWires43_2_5 elevenFourSeedWires43_2Suffix6 elevenFourSeedOrbitOK43_2_5 elevenFourSeedOrbitOK43_2Suffix6
private theorem elevenFourSeedOrbitOK43_2Suffix4 : ∀ q∈elevenFourSeedWires43_2Suffix4, orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_2 114 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_2 114 q) elevenFourSeedWires43_2_4 elevenFourSeedWires43_2Suffix5 elevenFourSeedOrbitOK43_2_4 elevenFourSeedOrbitOK43_2Suffix5
private theorem elevenFourSeedOrbitOK43_2Suffix3 : ∀ q∈elevenFourSeedWires43_2Suffix3, orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_2 114 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_2 114 q) elevenFourSeedWires43_2_3 elevenFourSeedWires43_2Suffix4 elevenFourSeedOrbitOK43_2_3 elevenFourSeedOrbitOK43_2Suffix4
private theorem elevenFourSeedOrbitOK43_2Suffix2 : ∀ q∈elevenFourSeedWires43_2Suffix2, orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_2 114 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_2 114 q) elevenFourSeedWires43_2_2 elevenFourSeedWires43_2Suffix3 elevenFourSeedOrbitOK43_2_2 elevenFourSeedOrbitOK43_2Suffix3
private theorem elevenFourSeedOrbitOK43_2Suffix1 : ∀ q∈elevenFourSeedWires43_2Suffix1, orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_2 114 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_2 114 q) elevenFourSeedWires43_2_1 elevenFourSeedWires43_2Suffix2 elevenFourSeedOrbitOK43_2_1 elevenFourSeedOrbitOK43_2Suffix2
private theorem elevenFourSeedOrbitOK43_2Suffix0 : ∀ q∈elevenFourSeedWires43_2Suffix0, orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_2 114 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_2 114 q) elevenFourSeedWires43_2_0 elevenFourSeedWires43_2Suffix1 elevenFourSeedOrbitOK43_2_0 elevenFourSeedOrbitOK43_2Suffix1

theorem elevenFourSeedOrbitOK43_2 : ∀ q∈elevenFourSeedWires43_2, orbitChoiceValid elevenFourSeedShape43 elevenFourSeedFix43_2 114 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourSeedShape43 elevenFourSeedFix43_2 114 q (by decide +kernel) (elevenFourSeedOrbitOK43_2Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
