import CardinalityElevenTwoTree43Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK43_2_0 : ∀ q∈elevenTwoWires43_2_0, orbitChoiceFast elevenTwoShape43 elevenTwoFix43_2 225 q := by decide +kernel
private theorem elevenTwoOrbitOK43_2_1 : ∀ q∈elevenTwoWires43_2_1, orbitChoiceFast elevenTwoShape43 elevenTwoFix43_2 225 q := by decide +kernel
private theorem elevenTwoOrbitOK43_2_2 : ∀ q∈elevenTwoWires43_2_2, orbitChoiceFast elevenTwoShape43 elevenTwoFix43_2 225 q := by decide +kernel
private theorem elevenTwoOrbitOK43_2_3 : ∀ q∈elevenTwoWires43_2_3, orbitChoiceFast elevenTwoShape43 elevenTwoFix43_2 225 q := by decide +kernel
private theorem elevenTwoOrbitOK43_2_4 : ∀ q∈elevenTwoWires43_2_4, orbitChoiceFast elevenTwoShape43 elevenTwoFix43_2 225 q := by decide +kernel
private theorem elevenTwoOrbitOK43_2Suffix3 : ∀ q∈elevenTwoWires43_2Suffix3, orbitChoiceFast elevenTwoShape43 elevenTwoFix43_2 225 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape43 elevenTwoFix43_2 225 q) elevenTwoWires43_2_3 elevenTwoWires43_2_4 elevenTwoOrbitOK43_2_3 elevenTwoOrbitOK43_2_4
private theorem elevenTwoOrbitOK43_2Suffix2 : ∀ q∈elevenTwoWires43_2Suffix2, orbitChoiceFast elevenTwoShape43 elevenTwoFix43_2 225 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape43 elevenTwoFix43_2 225 q) elevenTwoWires43_2_2 elevenTwoWires43_2Suffix3 elevenTwoOrbitOK43_2_2 elevenTwoOrbitOK43_2Suffix3
private theorem elevenTwoOrbitOK43_2Suffix1 : ∀ q∈elevenTwoWires43_2Suffix1, orbitChoiceFast elevenTwoShape43 elevenTwoFix43_2 225 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape43 elevenTwoFix43_2 225 q) elevenTwoWires43_2_1 elevenTwoWires43_2Suffix2 elevenTwoOrbitOK43_2_1 elevenTwoOrbitOK43_2Suffix2
private theorem elevenTwoOrbitOK43_2Suffix0 : ∀ q∈elevenTwoWires43_2Suffix0, orbitChoiceFast elevenTwoShape43 elevenTwoFix43_2 225 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape43 elevenTwoFix43_2 225 q) elevenTwoWires43_2_0 elevenTwoWires43_2Suffix1 elevenTwoOrbitOK43_2_0 elevenTwoOrbitOK43_2Suffix1

theorem elevenTwoOrbitOK43_2 : ∀ q∈elevenTwoWires43_2, orbitChoiceValid elevenTwoShape43 elevenTwoFix43_2 225 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape43 elevenTwoFix43_2 225 q (by decide +kernel) (elevenTwoOrbitOK43_2Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
