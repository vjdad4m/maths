import CardinalityElevenTwoTree126Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private theorem elevenTwoOrbitOK126_1_0 : ∀ q∈elevenTwoWires126_1_0, orbitChoiceFast elevenTwoShape126 elevenTwoFix126_1 28 q := by decide +kernel
private theorem elevenTwoOrbitOK126_1_1 : ∀ q∈elevenTwoWires126_1_1, orbitChoiceFast elevenTwoShape126 elevenTwoFix126_1 28 q := by decide +kernel
private theorem elevenTwoOrbitOK126_1_2 : ∀ q∈elevenTwoWires126_1_2, orbitChoiceFast elevenTwoShape126 elevenTwoFix126_1 28 q := by decide +kernel
private theorem elevenTwoOrbitOK126_1Suffix1 : ∀ q∈elevenTwoWires126_1Suffix1, orbitChoiceFast elevenTwoShape126 elevenTwoFix126_1 28 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape126 elevenTwoFix126_1 28 q) elevenTwoWires126_1_1 elevenTwoWires126_1_2 elevenTwoOrbitOK126_1_1 elevenTwoOrbitOK126_1_2
private theorem elevenTwoOrbitOK126_1Suffix0 : ∀ q∈elevenTwoWires126_1Suffix0, orbitChoiceFast elevenTwoShape126 elevenTwoFix126_1 28 q :=
  @orbitCoverage_append _ (fun q => orbitChoiceFast elevenTwoShape126 elevenTwoFix126_1 28 q) elevenTwoWires126_1_0 elevenTwoWires126_1Suffix1 elevenTwoOrbitOK126_1_0 elevenTwoOrbitOK126_1Suffix1

theorem elevenTwoOrbitOK126_1 : ∀ q∈elevenTwoWires126_1, orbitChoiceValid elevenTwoShape126 elevenTwoFix126_1 28 q := by
  intro q hq
  exact orbitChoiceFast_sound elevenTwoShape126 elevenTwoFix126_1 28 q (by decide +kernel) (elevenTwoOrbitOK126_1Suffix0 q hq)

end UnionClosedBoundary.FiniteMask
