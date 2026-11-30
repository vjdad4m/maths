import CardinalityElevenFourSeedTree43Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenFourSeedOrbitOK43_4_0 : ∀ q∈elevenFourSeedWires43_4_0, orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_4 115 q := by decide +kernel
private theorem elevenFourSeedOrbitOK43_4_1 : ∀ q∈elevenFourSeedWires43_4_1, orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_4 115 q := by decide +kernel
private theorem elevenFourSeedOrbitOK43_4_2 : ∀ q∈elevenFourSeedWires43_4_2, orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_4 115 q := by decide +kernel
private theorem elevenFourSeedOrbitOK43_4_3 : ∀ q∈elevenFourSeedWires43_4_3, orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_4 115 q := by decide +kernel
private theorem elevenFourSeedOrbitOK43_4_4 : ∀ q∈elevenFourSeedWires43_4_4, orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_4 115 q := by decide +kernel
private theorem elevenFourSeedOrbitOK43_4_5 : ∀ q∈elevenFourSeedWires43_4_5, orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_4 115 q := by decide +kernel
private theorem elevenFourSeedOrbitOK43_4_6 : ∀ q∈elevenFourSeedWires43_4_6, orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_4 115 q := by decide +kernel
private theorem elevenFourSeedOrbitOK43_4_7 : ∀ q∈elevenFourSeedWires43_4_7, orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_4 115 q := by decide +kernel
private theorem elevenFourSeedOrbitOK43_4_8 : ∀ q∈elevenFourSeedWires43_4_8, orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_4 115 q := by decide +kernel
private theorem elevenFourSeedOrbitOK43_4Suffix7 : ∀ q∈elevenFourSeedWires43_4Suffix7, orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_4 115 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_4 115 q) elevenFourSeedWires43_4_7 elevenFourSeedWires43_4_8 elevenFourSeedOrbitOK43_4_7 elevenFourSeedOrbitOK43_4_8
private theorem elevenFourSeedOrbitOK43_4Suffix6 : ∀ q∈elevenFourSeedWires43_4Suffix6, orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_4 115 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_4 115 q) elevenFourSeedWires43_4_6 elevenFourSeedWires43_4Suffix7 elevenFourSeedOrbitOK43_4_6 elevenFourSeedOrbitOK43_4Suffix7
private theorem elevenFourSeedOrbitOK43_4Suffix5 : ∀ q∈elevenFourSeedWires43_4Suffix5, orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_4 115 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_4 115 q) elevenFourSeedWires43_4_5 elevenFourSeedWires43_4Suffix6 elevenFourSeedOrbitOK43_4_5 elevenFourSeedOrbitOK43_4Suffix6
private theorem elevenFourSeedOrbitOK43_4Suffix4 : ∀ q∈elevenFourSeedWires43_4Suffix4, orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_4 115 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_4 115 q) elevenFourSeedWires43_4_4 elevenFourSeedWires43_4Suffix5 elevenFourSeedOrbitOK43_4_4 elevenFourSeedOrbitOK43_4Suffix5
private theorem elevenFourSeedOrbitOK43_4Suffix3 : ∀ q∈elevenFourSeedWires43_4Suffix3, orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_4 115 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_4 115 q) elevenFourSeedWires43_4_3 elevenFourSeedWires43_4Suffix4 elevenFourSeedOrbitOK43_4_3 elevenFourSeedOrbitOK43_4Suffix4
private theorem elevenFourSeedOrbitOK43_4Suffix2 : ∀ q∈elevenFourSeedWires43_4Suffix2, orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_4 115 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_4 115 q) elevenFourSeedWires43_4_2 elevenFourSeedWires43_4Suffix3 elevenFourSeedOrbitOK43_4_2 elevenFourSeedOrbitOK43_4Suffix3
private theorem elevenFourSeedOrbitOK43_4Suffix1 : ∀ q∈elevenFourSeedWires43_4Suffix1, orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_4 115 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_4 115 q) elevenFourSeedWires43_4_1 elevenFourSeedWires43_4Suffix2 elevenFourSeedOrbitOK43_4_1 elevenFourSeedOrbitOK43_4Suffix2
private theorem elevenFourSeedOrbitOK43_4Suffix0 : ∀ q∈elevenFourSeedWires43_4Suffix0, orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_4 115 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenFourSeedShape43 elevenFourSeedFix43_4 115 q) elevenFourSeedWires43_4_0 elevenFourSeedWires43_4Suffix1 elevenFourSeedOrbitOK43_4_0 elevenFourSeedOrbitOK43_4Suffix1

theorem elevenFourSeedOrbitOK43_4 : ∀ q∈elevenFourSeedWires43_4, orbitChoiceValid elevenFourSeedShape43 elevenFourSeedFix43_4 115 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenFourSeedShape43 elevenFourSeedFix43_4 115 q (by decide +kernel) (elevenFourSeedOrbitOK43_4Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
