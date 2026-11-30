import CardinalityElevenTwoTree43Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK43_1_0 : ∀ q∈elevenTwoWires43_1_0, orbitChoiceFast elevenTwoShape43 elevenTwoFix43_1 97 q := by decide +kernel
private theorem elevenTwoOrbitOK43_1_1 : ∀ q∈elevenTwoWires43_1_1, orbitChoiceFast elevenTwoShape43 elevenTwoFix43_1 97 q := by decide +kernel
private theorem elevenTwoOrbitOK43_1_2 : ∀ q∈elevenTwoWires43_1_2, orbitChoiceFast elevenTwoShape43 elevenTwoFix43_1 97 q := by decide +kernel
private theorem elevenTwoOrbitOK43_1_3 : ∀ q∈elevenTwoWires43_1_3, orbitChoiceFast elevenTwoShape43 elevenTwoFix43_1 97 q := by decide +kernel
private theorem elevenTwoOrbitOK43_1Suffix2 : ∀ q∈elevenTwoWires43_1Suffix2, orbitChoiceFast elevenTwoShape43 elevenTwoFix43_1 97 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape43 elevenTwoFix43_1 97 q) elevenTwoWires43_1_2 elevenTwoWires43_1_3 elevenTwoOrbitOK43_1_2 elevenTwoOrbitOK43_1_3
private theorem elevenTwoOrbitOK43_1Suffix1 : ∀ q∈elevenTwoWires43_1Suffix1, orbitChoiceFast elevenTwoShape43 elevenTwoFix43_1 97 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape43 elevenTwoFix43_1 97 q) elevenTwoWires43_1_1 elevenTwoWires43_1Suffix2 elevenTwoOrbitOK43_1_1 elevenTwoOrbitOK43_1Suffix2
private theorem elevenTwoOrbitOK43_1Suffix0 : ∀ q∈elevenTwoWires43_1Suffix0, orbitChoiceFast elevenTwoShape43 elevenTwoFix43_1 97 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape43 elevenTwoFix43_1 97 q) elevenTwoWires43_1_0 elevenTwoWires43_1Suffix1 elevenTwoOrbitOK43_1_0 elevenTwoOrbitOK43_1Suffix1

theorem elevenTwoOrbitOK43_1 : ∀ q∈elevenTwoWires43_1, orbitChoiceValid elevenTwoShape43 elevenTwoFix43_1 97 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape43 elevenTwoFix43_1 97 q (by decide +kernel) (elevenTwoOrbitOK43_1Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
